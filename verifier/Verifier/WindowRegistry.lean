import Verifier.RuntimeWindow

/-! A deterministic registry simulator. Commands supply the allocator
choice and external I/O results. The simulator computes fresh handles,
observations, accepted output bytes and all changes to storage. -/
namespace Gnosis.Verifier.Stream.WindowAdapter
open Gnosis.Runtime.Window
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Statement.IO (Device)
open Statement.Buffers (request release)
open Channel (view)

structure Registry where
  issued : Nat := 0
  slots : Nat -> Option Block := fun _ => none
  history : List Channel.Event := []

def Registry.set (q : Registry) (i : Nat) (v : Option Block) :=
  {q with slots := fun j => if i = j then v else q.slots j}

def Registry.grow (q : Registry) (n : Nat) :=
  {q.set (q.issued + 1) (some (.mk (List.replicate n 0) 0)) with issued := q.issued + 1}

def Slot (s : Device) (i : Nat) : Option Block -> Prop
  | none => lookup s.heap i = none
  | some b => Matches s i b

structure Represents (q : Registry) (s : Device) : Prop where
  count : q.issued = s.heap.length
  log : q.history = s.history
  slot : forall i, Slot s i (q.slots i)
  fresh : forall j, q.issued < j -> view j s.history = []

variable {s t : Device} {q : Registry} {i j n limit : Nat} {b : Block}
  {fd : Int32} {r : Int64} {bs : List UInt8}

theorem initial : Represents {} {} := by
  refine .mk rfl rfl ?_ (fun _ _ => rfl)
  intro i
  cases i <;> rfl

theorem Represents.get (rep : Represents q s) (hit : q.slots i = some b) :
    Matches s i b := by
  have m := rep.slot i
  rw [hit] at m
  exact m

theorem Represents.existsBlock (rep : Represents q s) (live : exists old, lookup s.heap i = some old) :
    exists b, q.slots i = some b := by
  have m := rep.slot i
  cases eq : q.slots i with
  | some b => exact .intro b rfl
  | none =>
    rw [eq,Slot] at m
    let .intro _ ok := live
    rw [m] at ok
    contradiction

theorem Slot.keep {x : Option Block} (ok : Slot s i x) (same : lookup t.heap i = lookup s.heap i)
    (log : view i t.history = view i s.history) : Slot t i x := by
  cases x with
  | none => exact same.trans ok
  | some b =>
    change Matches s i b at ok
    exact Matches.mk (by rw [same]; exact ok.live) ok.bound (ok.data.trans log.symm)
      (ok.visible.keep log same)

theorem Represents.grow (rep : Represents q s) (n : Nat) :
    Represents (q.grow n) {s with heap := s.heap ++ [some (List.replicate n none)]} := by
  let cells : Memory.Bytes := List.replicate n none
  have newLive : lookup (s.heap ++ [some cells]) (q.issued + 1) = some cells := by
    rw [rep.count]; exact newBlock s.heap cells
  refine .mk (by simp [Registry.grow,rep.count]) rep.log ?_ ?_
  . intro j
    simp only [Registry.grow,Registry.set]
    split
    . rename_i eq
      subst j
      have hist := rep.fresh (q.issued + 1) (Nat.lt_succ_self _)
      refine Matches.mk (.intro cells (.intro newLive (by simp [cells]))) (Nat.zero_le _) ?_ ?_
      . exact hist.symm
      . simp only [Pool.Visible,hist]
        refine .intro rfl (read_exact.mpr (.intro cells (.intro newLive (.intro (Nat.zero_le _) ?_))))
        rfl
    . rename_i ne
      refine (rep.slot j).keep ?_ rfl
      by_cases priorId : j <= s.heap.length
      . exact prior cells priorId
      have old : lookup s.heap j = none := by
        cases j with
        | zero => rfl
        | succ j => simp [lookup,List.getElem?_eq_none (by omega : s.heap.length <= j)]
      rw [old]
      have cnt := rep.count
      cases j with
      | zero => rfl
      | succ j =>
        rw [lookup,List.getElem?_eq_none (by simp; omega)]
        rfl
  . intro j later
    exact rep.fresh j (Nat.lt_trans (Nat.lt_succ_self _) later)

theorem Represents.free (rep : Represents q s) (hit : q.slots i = some b) :
    Represents (q.set i none) {s with heap := s.heap.set (i-1) none} := by
  let .intro _ (.intro live _) := (rep.get hit).live
  refine .mk (by simp [Registry.set,rep.count]) rep.log ?_ rep.fresh
  intro j
  simp only [Registry.set]
  split
  . rename_i eq
    subst j
    exact Memory.update live none
  . rename_i ne
    exact (rep.slot j).keep (other live ne _) rfl

theorem Represents.fill {next : Block} (rep : Represents q s) (id : i < 2^63)
    (small : n < 2^63) (move : Statement.IO.Step limit s (Statement.IO.input fd i n r) t)
    (log : t.history = .received fd i bs :: s.history) (new : Matches t i next) :
    Represents {q.set i (some next) with history := .received fd i bs :: q.history} t := by
  let .intro _ (.intro _ (.intro stored _)) := move.read id small
  let .intro _ (.intro _ (.intro live (.intro _ (.intro _ (.intro _ (.intro _ rest)))))) := write_safe stored
  have size : t.heap.length = s.heap.length := by
    let .intro _ (.intro _ (.intro _ (.intro _ eq))) := write_exact.mp stored
    rw [eq,List.length_set]
  have old : i <= q.issued := by rw [rep.count]; exact (issued live).2
  refine .mk (rep.count.trans size.symm) (by simp [rep.log,log]) ?_ ?_
  . intro j
    simp only [Registry.set]
    split
    . rename_i eq; subst j; exact new
    . rename_i ne
      exact (rep.slot j).keep (rest j ne) (by simp [log,view,Ne.symm ne])
  . intro j later
    change q.issued < j at later
    simp [log,view,show Not (j = i) by omega,rep.fresh j later]

theorem Represents.sent (rep : Represents q s) (fd : Int32) (i : Nat) (part : List UInt8) :
    Represents {q with history := .accepted fd i part :: q.history}
      {s with history := .accepted fd i part :: s.history} :=
  .mk rep.count (by simp [rep.log]) (fun j => (rep.slot j).keep rfl rfl) rep.fresh

end Gnosis.Verifier.Stream.WindowAdapter
