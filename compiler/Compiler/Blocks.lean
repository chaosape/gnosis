import Compiler.Temporaries

/-! An executable block target. Labels are indices into the current
procedure. There are no nested commands, expression trees or implicit
fall-through edges. A missing label faults. None denotes normal exit
of a fragment without a returned word. -/
namespace Gnosis.Compiler.Machine.Blocks

abbrev Edge := Option Nat

inductive Tail where
  | jump (to : Edge)
  | write (slot src : Nat) (to : Edge)
  | ret (src : Nat)
  | cond (test yes no : Nat)
  | invoke (symbol : Callee) (left right dst to : Nat)
  | trap

structure Block where
  defs : List Op
  last : Tail

abbrev Table := List Block

structure Program where
  entry : String
  functions : List (Prod String Table)

def lookup (p : Program) (sym : String) :=
  (p.functions.find? (fun f => f.1 == sym)).map Prod.snd

inductive Transfer where
  | go (to : Edge) (m : Store)
  | ret (v : Word)
  | invoke (sym : Callee) (x y : Word) (dst to : Nat)

def select (v : Word) (yes no : Nat) (m : Store) : Trace Transfer :=
  match v with
  | .bit b => .done (.go (some (if b == 1 then yes else no)) m)
  | _ => .fault

def Tail.eval (m r : Store) : Tail -> Trace Transfer
  | .jump to => .done (.go to m)
  | .write dst src to => .read ((r src).map (fun v => .go to (store m dst v)))
  | .ret src => .read ((r src).map Transfer.ret)
  | .cond i yes no => match r i with
    | some v => select v yes no m
    | none => .fault
  | .invoke sym i j dst to => .read (do return .invoke sym (<- r i) (<- r j) dst to)
  | .trap => .fault

def Block.eval (m : Store) (b : Block) : Trace Transfer :=
  steps m b.defs 0 (fun _ => none) (fun r => b.last.eval m r)

abbrev Runner := Table -> Nat -> Store -> Trace Exit

def jump (run : Runner) (bs : Table) (to : Edge) (m : Store) : Trace Exit :=
  match to with
  | none => .done (.next m)
  | some pc => run bs pc m

def resume (run : Runner) (bs : Table) (to : Edge) : Exit -> Trace Exit
  | .next m => jump run bs to m
  | .ret w => .done (.ret w)

def transfer (p : Program) (run : Runner) (bs : Table) (m : Store) : Transfer -> Trace Exit
  | .go to s => jump run bs to s
  | .ret w => .done (.ret w)
  | .invoke sym x y dst to =>
    match lookup p sym.name with
    | none => .fault
    | some callee => do
      let out <- run callee 0 (frame (sym.args x y))
      match out with
      | .next _ => .fault
      | .ret v => run bs to (store m dst v)

/-- One fuel unit per block on a path. A call and its return
continuation both receive the remaining budget in separate frames. -/
def run (p : Program) : Nat -> Runner
  | 0 => fun _ _ _ => .timeout
  | f+1 => fun bs pc m => match bs[pc]? with
    | none => .fault
    | some b => b.eval m >>= transfer p (run p f) bs m

def execute (p : Program) (args : List Word) (fuel : Nat) : Trace Word :=
  match lookup p p.entry with
  | none => .fault
  | some bs => do
    let out <- run p fuel bs 0 (frame args)
    match out with
    | .next _ => .fault
    | .ret v => .done v

def single (e : Term) (tail : Nat -> Tail) : Block :=
  let a := emit 0 e
  .mk a.ops (tail (a.dst 0))

def call (sym : Callee) (x y : Term) (dst to : Nat) : Block :=
  let a := emit 0 x
  let i := 0 + a.ops.length
  let b := emit i y
  .mk (a.ops ++ b.ops) (.invoke sym (a.dst 0) (b.dst i) dst to)

def width : Cmd -> Nat
  | .set _ _ k | .effect _ k | .invoke _ _ _ _ k => 1 + width k
  | .seq a b => width a + width b
  | .cond _ a b | .loop _ a b => 1 + (width a + width b)
  | _ => 1

/-- The two arms share a continuation. A live loop body jumps back
to its guard. A return ignores its continuation, even inside a loop. -/
def layout (pc : Nat) (to : Edge) : Cmd -> Table
  | .set i e k =>
    single e (fun src => .write i src (some (pc+1))) :: layout (pc+1) to k
  | .put i e => [single e (fun src => .write i src to)]
  | .discard e => [single e (fun _ => .jump to)]
  | .effect e k => single e (fun _ => .jump (some (pc+1))) :: layout (pc+1) to k
  | .ret e => [single e Tail.ret]
  | .cond e a b =>
    let other := pc+1+width a
    single e (fun src => .cond src (pc+1) other) ::
      (layout (pc+1) to a ++ layout other to b)
  | .loop e body after =>
    let other := pc+1+width body
    single e (fun src => .cond src (pc+1) other) ::
      (layout (pc+1) (some pc) body ++ layout other to after)
  | .seq a b =>
    let second := pc + width a
    layout pc (some second) a ++ layout second to b
  | .invoke sym a b i k => call sym a b i (pc+1) :: layout (pc+1) to k
  | .trap => [.mk [] .trap]

def lower (p : Code) : Program :=
  .mk p.entry (p.table.map fun f => (f.name, layout 0 none f.body))

theorem lookup_lower (p : Code) (sym : String) :
    lookup (lower p) sym = (find p sym).map (fun f => layout 0 none f.body) := by
  simp only [lower, lookup, find, List.find?_map, Option.map_map, Function.comp_def]

theorem layout_length (pc : Nat) (to : Edge) (c : Cmd) :
    (layout pc to c).length = width c := by
  induction c generalizing pc to <;> simp [layout, width, *, Nat.add_comm]

theorem run_mono (p : Program) {f g : Nat} (le : f <= g) (bs : Table) (pc : Nat) (m : Store) :
    Below (run p f bs pc m) (run p g bs pc m) := by
  induction f generalizing g bs pc m with
  | zero => rw [run]; exact .timeout
  | succ f ih =>
    cases g with
    | zero => contradiction
    | succ g =>
      have step := ih (Nat.le_of_succ_le_succ le)
      rw [run, run]
      dsimp only
      split
      . exact .fault
      . apply (Below.refl _).bind
        intro move
        cases move with
        | ret => exact .done
        | go dest => cases dest <;> first | exact .done | exact step ..
        | invoke =>
          simp only [transfer]
          split
          . exact .fault
          . apply (step ..).bind
            intro out
            cases out
            . exact .fault
            . exact step ..

theorem execute_mono (p : Program) (args : List Word) {f g : Nat} (le : f <= g) :
    Below (execute p args f) (execute p args g) := by
  unfold execute
  split
  . exact .fault
  . exact (run_mono p le ..).bind (fun _ => .refl _)

end Gnosis.Compiler.Machine.Blocks
