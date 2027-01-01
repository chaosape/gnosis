import Compiler.FlatEntry
import Compiler.ScalarSafety

/-! Execute a flat suffix in its enclosing procedure. Fuel counts
nested segment, store and call continuations. A call allocates a fresh
bank and its continuation retains the caller's bank and instruction
suffix. The flat target has no incoming live registers at a branch,
store or call return. Adjacent scalar chunks share their registers. -/
namespace Gnosis.Compiler.Machine.Named.Flat
open Blocks.Frames (Bank)
open Gnosis.Language

abbrev Runner := Fragment -> Bank -> Continue

def reject : Boundary := fun _ _ _ => .fault

def start (run : Runner) (f : Function) (args : List Word) : Trace Word :=
  match entry f args with
  | none => .fault
  | some bank => run (plan f) bank (lower f.body 0).lines

def dispatch (p : Module) (run : Runner) : Call := fun sym a b k =>
  match find p sym.name with
  | none => .fault
  | some f => start run f (sym.args a b) >>= k

def boundary (p : Module) (run : Runner) (x : Fragment) (bank : Bank) :=
  calling x bank (dispatch p run) (run x) (storing x bank (run x) reject)

def executeFrom (p : Module) : Nat -> Runner
  | 0 => fun _ _ _ => .timeout
  | fuel+1 => fun x bank code =>
    let run := executeFrom p fuel
    segment x bank (run x bank) (boundary p run x bank) code (fun _ => none)

def execute (p : Module) (args : List Word) (fuel : Nat) : Trace Word :=
  match find p p.entry with
  | none => .fault
  | some f => start (executeFrom p fuel) f args

theorem startFrame {p : Module} {ir : String} (rendered : text p = .ok ir)
    {f : Function} (member : List.Mem f p.table)
    {args : List Word} (typed : Scalar.Inputs (cells f.params).reverse args) (run : Runner) :
    exists bank mem, start run f args = run (plan f) bank (lower f.body 0).lines /\
      Storage.Represents (plan f) bank mem /\ Scalar.Ready (cells f.params) (frame args) mem := by
  have safe := (printed rendered).2 f member
  have sep := safe.distinct
  simp only [Scalar.distinct,plan,decide_eq_true_eq,List.map_append,List.map_cons,
    List.nodup_cons,List.nodup_append,List.map_reverse] at sep
  have distinct : Scalar.distinct (cells f.params) := by
    simp only [Scalar.distinct,decide_eq_true_eq]
    exact (List.reverse_perm _).nodup sep.1.2
  let .intro bank (.intro mem (.intro eq after)) := enter safe distinct typed
  exact .intro bank (.intro mem (.intro (by rw [start,eq]) after))

theorem callReturn {p : Module} {ir : String} (rendered : text p = .ok ir)
    {x : Fragment} {bank : Bank} {mem : Scalar.Memory} {m : Store} {slots : List Local}
    {pre tail : List Line} {c : Local} {sym : Callee} {a b : Scalar.Output} {u w : Term} {n : Nat}
    (safe : Safe x) (rep : Storage.Represents x bank mem) (slotsOk : Scalar.Frame slots m mem)
    (first : Scalar.compile slots n u = some a)
    (second : Scalar.compile slots a.next w = some b)
    (arg : Not (a.result.ty = .unit))
    (atCall : x.lines = pre ++ (scalar a ++ (scalar b ++
      .invoke sym a.result b.result b.next :: .store c (.reg .i32 (.temp b.next)) :: tail)))
    {f : Function} (target : find p sym.name = some f)
    (typed : forall left right, Scalar.Has a.result.ty left -> Scalar.Has b.result.ty right ->
      Scalar.Inputs (cells f.params).reverse (sym.args left right))
    (fuel : Nat) :
    let run := executeFrom p fuel
    exists i, Located x c i /\
      executeFrom p (fuel+1) x bank (scalar a ++ (scalar b ++
        .invoke sym a.result b.result b.next :: .store c (.reg .i32 (.temp b.next)) :: tail)) =
        Named.eval mem a (fun left => Named.eval mem b (fun right =>
          start run f (sym.args left right) >>= fun result =>
            run x (Blocks.Frames.set bank i result) tail)) /\
      (forall result, Storage.Represents x (Blocks.Frames.set bank i result) (Scalar.put mem c result)) /\
      forall left right, Scalar.Has a.result.ty left -> Scalar.Has b.result.ty right ->
        exists fresh localMem,
          start run f (sym.args left right) = run (plan f) fresh (lower f.body 0).lines /\
          Storage.Represents (plan f) fresh localMem /\
          Scalar.Ready (cells f.params) (frame (sym.args left right)) localMem := by
  let run := executeFrom p fuel
  let .intro i (.intro located (.intro same frameOK)) :=
    invoke safe rep slotsOk first second arg atCall (run x bank)
      (dispatch p run) (run x) (storing x bank (run x) reject) (fun _ => none)
  refine .intro i (.intro located (.intro ?_ (.intro frameOK ?_)))
  . simp only [dispatch,target] at same
    exact same
  . intro left right h g
    exact startFrame rendered (List.mem_of_find?_eq_some target) (typed left right h g) run

end Gnosis.Compiler.Machine.Named.Flat
