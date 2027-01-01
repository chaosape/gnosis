import Verifier.FoldStep

namespace Gnosis.Verifier.Stream.Scan.Fold
open Gnosis.Language
open Gnosis.Verifier.Cli (Arg)
open Symbolic (Term World Keys Every Chain Replies)
variable {k : Policy} {s : Spec} {a : Strategy} {rows : Table} {p : Program}
  {inv : Invariant} {body : Stmt} {active : Keys} {many : Bool}

def footer (k : Policy) (fin : Replies) : Visit k :=
  let b := Branch.mk .finish false false false
  .mk fin (fun _ => false) [] (by intro m; cases m) b (.head _) 3 (by decide) []
    [({k.channel with fd := useFD b 3} : Channel).input.reply 0] (by decide) .eof

def matchesArgs (xs : List (Visit k)) (args : List Arg) :=
  xs.map Visit.arg = args /\ forall v, List.Mem v xs -> v.b.kind = classify v.arg

theorem visitsExist (k : Policy) (args : List Arg)
    (clean : forall x, List.Mem x args -> Not (List.Mem 0 x)) :
    exists vs : List (Visit k), matchesArgs vs args := by
  induction args with
  | nil => exact .intro [] (.intro rfl (by intro x h; cases h))
  | cons x xs ih =>
    let .intro tail good := ih (fun y h => clean y (.tail _ h))
    let b := Branch.mk (classify x) false false false
    have allowed : legal b := by
      unfold b legal
      cases classify x <;> first | exact .head _ | exact .tail _ (.head _)
    let v : Visit k := .mk (fun _ => false) (fun _ => false) x (clean x (.head _)) b allowed 3 (by decide) []
      [({k.channel with fd := useFD b 3} : Channel).input.reply 0] (by decide) .eof
    refine .intro (v :: tail) (.intro (by rw [List.map_cons,good.1]) ?_)
    intro y hit
    cases hit with
    | head => rfl
    | tail _ h => exact good.2 y h

def initial (i n : Nat) : State := .mk (Int32.ofNat i) n true false (fun _ => 0)

def attempted (active : Keys) : List (Visit k) -> List (Visit k)
  | [] => []
  | v :: vs => v :: (if stop active v then [] else attempted active vs)

def run (s : Spec) (k : Policy) (active : Keys) (many : Bool) (fin : Replies) (st : State) :
    List (Visit k) -> Prod Calls State
  | [] => if many then (record s active st (footer k fin), advance s active many st (footer k fin))
    else ([], st)
  | v :: vs =>
    let u := advance s active many st v
    if stop active v then (record s active st v, u) else
    let next := run s k active many fin u vs
    (record s active st v ++ next.1, next.2)

theorem positive (i : Nat) (small : i < 2^31) (pos : 1 <= i) : 1 <= Int32.ofNat i := by
  rw [Int32.le_iff_toInt_le, Int32.toInt_ofNat_of_lt small]
  have one : (1 : Int32).toInt = 1 := rfl
  omega

theorem notFinal (arg : Arg) : Not (classify arg = .finish) := by
  unfold classify
  split <;> intro h <;> cases h

structure At (xs : List (Visit k)) (many : Bool) (i : Nat) (st : State) : Prop where
  pos : 1 <= i
  small : i + xs.length < 2^31
  index : st.cursor = Int32.ofNat i
  count : st.remaining = xs.length
  running : st.more = (decide (0 < xs.length) || many)

theorem continueAt {i : Nat} {v : Visit k} {vs : List (Visit k)} {st : State}
    (h : At (v :: vs) many i st) (kind : v.b.kind = classify v.arg) :
    Ready st v.b /\ (if stop active v then (advance s active many st v).more = false
      else At vs many (i+1) (advance s active many st v)) := by
  have ne : Not (v.b.kind = .finish) := fun h => notFinal v.arg (kind.symm.trans h)
  have small := h.small
  rw [List.length_cons] at small
  constructor
  . refine .intro (by rw [h.index]; exact positive i (by omega) h.pos) ?_
    simp [h.count, h.running, ne]
    omega
  split
  . rename_i yes; simp [advance,ne,yes]
  rename_i no
  refine .mk (by omega) (by omega) ?_ ?_ ?_
  . simp [advance, ne, h.index]
  . simp [advance, ne, h.count]
  . simp [advance, ne, h.count, no]

theorem chain (fin : Replies) {i : Nat} {xs : List (Visit k)} {st : State}
    (valid : forall v, List.Mem v xs -> v.b.kind = classify v.arg)
    (h : At xs many i st) :
    let pair := run s k active many fin st xs
    Chain (EdgeRun s k active many) st pair.1 pair.2 /\
    pair.2.more = false := by
  induction xs generalizing i st with
  | nil =>
    have size : i < 2^31 := by simpa using h.small
    have left : st.remaining = 0 := h.count
    have go : st.more = many := by simpa using h.running
    cases many
    . exact .intro .done go
    . have enabled : Ready st (footer k fin).b := by
        refine .intro ?_ (.intro (by rw [left]; decide) (.intro go left))
        rw [h.index]
        exact positive i size h.pos
      have first : EdgeRun s k active true st (record s active st (footer k fin)) (advance s active true st (footer k fin)) :=
        .intro (footer k fin) (.intro enabled (.intro rfl rfl))
      exact .intro (by simpa [run] using Chain.more first Chain.done) rfl
  | cons v vs ih =>
    let .intro pre step := continueAt (s := s) (active := active) h (valid v (.head _))
    have edge : EdgeRun s k active many st (record s active st v) (advance s active many st v) :=
      .intro v (.intro pre (.intro rfl rfl))
    simp only [run]
    split
    . rename_i yes
      rw [ite_eq_left yes] at step
      exact .intro (by simpa using Chain.more edge Chain.done) step
    rename_i no
    rw [ite_eq_right no] at step
    let .intro tail done := ih (fun x hit => valid x (.tail _ hit)) step
    exact .intro (.more edge tail) done

-- The first cell is the mutable guard. The remaining stack describes
-- all loop-carried facts, in the physical order specified by the proof.
def Guarded (inv : Invariant) := exists tail, inv.cells = (inv.loop, Field.running) :: tail

theorem guard {st : State} {base : EvalEnv} {cs : Calls} (shape : Guarded inv) :
    Calculates (.var inv.loop) (store inv k active many base st) cs (.bool st.more) cs := by
  let .intro tail h := shape
  apply Calculates.var
  simp [store,Symbolic.frame,Symbolic.extend,cells,h,slot,snap,EvalEnv.lookup?,Term.val]

theorem iterate (safe : s.names.safe) (steps : validates s a rows = true)
    (labelOK : inv.echo.out = k.print.out /\ inv.echo.gap = k.print.space)
    (shape : Guarded inv) (edges : EveryEdge p inv s a k body active many)
    (base : EvalEnv) {st out : State} {cs : Calls} (rest : Calls)
    (path : Chain (EdgeRun s k active many) st cs out) (exit : out.more = false) :
    Iterates p (.var inv.loop) body (store inv k active many base st)
      (cs ++ rest) (store inv k active many base out) rest := by
  apply Chain.loop (store inv k active many base) _ path
  . rw [<- exit]
    exact guard shape
  intro state calls next suffix transition
  refine .intro ?_ (edgeRun safe steps labelOK edges base transition suffix)
  let .intro _ (.intro ok _) := transition
  rw [<- ok.2.2.1]
  exact guard shape

end Gnosis.Verifier.Stream.Scan.Fold
