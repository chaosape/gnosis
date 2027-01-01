import Compiler.FlatCall
import Compiler.NamedAgreement

/-! Execute the entry stores in text order, from a newly allocated bank.
The parameter list in the named semantics has the reverse order. -/
namespace Gnosis.Compiler.Machine.Named.Flat
open Gnosis.Language
open Blocks.Frames (Bank set)
open Scalar (Inputs Memory install put)

def setup (x : Fragment) : List Line -> Nat -> List Word -> Bank -> Option Bank
  | [], _, [], bank => some bank
  | .parameter cell index :: lines, n, w :: args, bank => do
    guard (index == n)
    let i <- address x cell.pointer
    setup x lines (n+1) args (set bank i w)
  | _, _, _, _ => none

def entry (f : Function) (args : List Word) : Option Bank := do
  let x := plan f
  let .store c (.lit .i32 (.w32 0)) :: lines := x.lines | none
  let i <- address x c.pointer
  setup x (lines.take (cells f.params).length) 0 args (set (Storage.empty x) i (.w32 0))

def params (cs : List Local) (n : Nat) :=
  (cs.zipIdx n).map fun (c,i) => Line.parameter c i

variable {x : Fragment} {bank : Bank} {mem : Memory} {cs : List Local}
  {ws : List Word} {n : Nat}

private theorem lengthEq (fits : Inputs cs ws) : cs.length = ws.length := by
  induction cs generalizing ws with
  | nil => cases ws <;> first | rfl | cases fits
  | cons c cs ih =>
    cases ws with
    | nil => cases fits
    | cons w ws => exact congrArg Nat.succ (ih fits.2)

private theorem installLast (cs : List Local) (ws : List Word) (eq : cs.length = ws.length)
    (c : Local) (w : Word) :
    install mem (cs ++ [c]) (ws ++ [w]) = install (put mem c w) cs ws := by
  induction cs generalizing ws with
  | nil => cases ws <;> first | rfl | cases eq
  | cons a xs ih =>
    cases ws with
    | nil => cases eq
    | cons b ys =>
      simp only [List.cons_append,install]
      rw [ih ys (Nat.succ.inj eq)]

theorem setupLength (safe : Safe x) (rep : Storage.Represents x bank mem)
    (fits : cs.length = ws.length) (found : forall l, List.Mem l (params cs n) -> List.Mem l x.lines) :
    exists out, setup x (params cs n) n ws bank = some out /\
      Storage.Represents x out (install mem cs.reverse ws.reverse) := by
  induction cs generalizing ws n bank mem with
  | nil =>
    cases ws with
    | nil => exact .intro bank (.intro rfl rep)
    | cons => contradiction
  | cons c cs ih =>
    cases ws with
    | nil => contradiction
    | cons w rest =>
      have eq : params (c :: cs) n = .parameter c n :: params cs (n+1) := by
        simp [params,List.zipIdx_cons]
      rw [eq] at found |-
      let .intro i loc := safe.access _ (found _ (.head _)) c rfl
      let .intro t (.intro run rel) := ih (Storage.assign safe rep loc w) (Nat.succ.inj fits)
        (fun l m => found l (.tail _ m))
      refine .intro t (.intro ?_ ?_)
      . simp [setup,addressOf safe loc,run,guard]
      . rw [List.reverse_cons,List.reverse_cons,installLast _ _ (by simp [Nat.succ.inj fits])]
        exact rel

theorem setupCorrect (safe : Safe x) (rep : Storage.Represents x bank mem)
    (fits : Inputs cs ws) (found : forall l, List.Mem l (params cs n) -> List.Mem l x.lines) :
    exists out, setup x (params cs n) n ws bank = some out /\
      Storage.Represents x out (install mem cs.reverse ws.reverse) :=
  setupLength safe rep (lengthEq fits) found

private theorem installLive (a b : Memory) (cs : List Local) (ws : List Word)
    (size : cs.length = ws.length) (c : Local) (m : List.Mem c cs) :
    install a cs ws c.pointer = install b cs ws c.pointer := by
  induction cs generalizing ws with
  | nil => cases m
  | cons x xs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      cases m with
      | head => simp [install,put]
      | tail _ member =>
        simp only [install,put,ih ws (Nat.succ.inj size) member]

theorem enterFrame {f : Function} (safe : Safe (plan f))
    (sep : Scalar.distinct (cells f.params)) (fits : (cells f.params).reverse.length = ws.length) :
    exists bank mem, entry f ws = some bank /\
      Storage.Represents (plan f) bank mem /\
      Scalar.Frame (cells f.params) (Machine.frame ws) mem := by
  let scratch := Local.mk .i32 "%rng.scratch"
  have head : List.Mem (.store scratch (.lit .i32 (.w32 0))) (plan f).lines := .head _
  let .intro i loc := safe.access _ head scratch rfl
  let start := Storage.assign safe (Storage.initial _) loc (.w32 0)
  have found : forall l, List.Mem l (params (cells f.params).reverse 0) ->
      List.Mem l (plan f).lines :=
    fun _ m => .tail _ (List.mem_append_left _ m)
  let .intro out (.intro ran final) := setupLength safe start fits found
  rw [List.reverse_reverse] at final
  refine .intro out (.intro _ (.intro ?_ (.intro final ?_)))
  case refine_2 =>
    intro i c hit
    have same := fits
    rw [installLive _ (fun _ => none) _ _ (by simpa using same) c (List.mem_of_getElem? hit)]
    exact Named.enter (f := f) sep ws _ _ hit
  have eq : (plan f).lines =
      .store scratch (.lit .i32 (.w32 0)) ::
        (params (cells f.params).reverse 0 ++ (lower f.body 0).lines) := rfl
  have len : (params (cells f.params).reverse 0).length = (cells f.params).length := by
    simp [params]
  have take : (params (cells f.params).reverse 0 ++ (lower f.body 0).lines).take
      (cells f.params).length = params (cells f.params).reverse 0 := by
    rw [<- len,List.take_left]
  simp [entry,eq,take,addressOf safe loc]
  exact ran

theorem enter {f : Function} (safe : Safe (plan f))
    (sep : Scalar.distinct (cells f.params)) (fits : Inputs (cells f.params).reverse ws) :
    exists bank mem, entry f ws = some bank /\
      Storage.Represents (plan f) bank mem /\
      Scalar.Ready (cells f.params) (Machine.frame ws) mem := by
  let .intro b (.intro m (.intro eq (.intro rep frameOk))) := enterFrame safe sep (lengthEq fits)
  have ready := Scalar.enter (fun _ => none) (cells f.params).reverse ws (by simpa using sep) fits
  rw [List.reverse_reverse] at ready
  exact .intro b (.intro m (.intro eq (.intro rep (.mk sep frameOk ready.init))))

end Gnosis.Compiler.Machine.Named.Flat
