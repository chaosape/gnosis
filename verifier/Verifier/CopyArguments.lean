import Verifier.CliHandoff
import Verifier.CliCopy

/-! Relate the operand ABI to every open request of the checked copy
entry. Identical filenames are separate positions. A failed open still
consumes its input position. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language
open Gnosis.Libraries.Arguments (View)

def opens : Calls -> List Int32
  | [] => []
  | .mk .openInput [.i32 i] _ :: cs => i :: opens cs
  | _ :: cs => opens cs

variable {cap n i off : Nat} {arg fd : Int32} {cs tail : Calls}
  {bs out pending : Data} {r : Result}

private theorem Drain.opens_eq (d : Drain off bs cs tail out pending) :
    opens cs = opens tail := by
  induction d with
  | done | stop => rfl
  | step _ _ _ ih => exact ih

private theorem Reads.opens_eq (h : Reads cap arg fd cs tail r) :
    opens cs = opens tail /\ (r.stopped = true -> r.failed = true) := by
  induction h with
  | eof | error => exact .intro rfl (by simp)
  | abort _ _ _ d => exact .intro d.opens_eq (fun _ => rfl)
  | more _ _ d _ ih => exact .intro (d.opens_eq.trans ih.1) ih.2

private theorem Input.opens_eq (h : Input cap i cs tail r) :
    opens cs = (if i = 0 then [] else [Int32.ofNat i]) ++ opens tail /\
    (r.stopped = true -> r.failed = true) := by
  cases h with
  | stdin x => exact x.opens_eq
  | missing _ pos => rw [ite_eq_right (Nat.ne_of_gt pos)]; exact .intro rfl (fun _ => rfl)
  | file pos _ x =>
    rw [ite_eq_right (Nat.ne_of_gt pos)]
    exact .intro (congrArg (List.cons _) x.opens_eq.1) x.opens_eq.2
  | closeError pos _ x =>
    rw [ite_eq_right (Nat.ne_of_gt pos)]
    exact .intro (congrArg (List.cons _) x.opens_eq.1) (fun _ => rfl)

private theorem Inputs.files (h : Inputs cap i n cs tail r) (pos : 0 < i) :
    exists k, k <= n /\ opens cs = (List.range' i k).map Int32.ofNat ++ opens tail /\
      (r.failed = false -> k = n) := by
  induction h with
  | done => exact .intro 0 (.intro (by decide) (.intro rfl (fun _ => rfl)))
  | stop x stop =>
    refine .intro 1 (.intro (by omega) (.intro ?_ ?_))
    . rw [x.opens_eq.1, ite_eq_right (Nat.ne_of_gt pos)]
      rfl
    . intro good
      have bad := x.opens_eq.2 stop
      rw [good] at bad
      contradiction
  | next x _ _ ih =>
    let .intro k (.intro bound (.intro eq all)) := ih (by omega)
    refine .intro (k+1) (.intro (by omega) (.intro ?_ ?_))
    . rw [x.opens_eq.1, ite_eq_right (Nat.ne_of_gt pos), eq]
      rfl
    . intro good
      simp only [Result.thenDo, Bool.or_eq_false_iff] at good
      rw [all good.2]

private theorem stdinOpens (h : Inputs cap 0 1 cs tail r) : opens cs = opens tail := by
  cases h with
  | stop x _ => exact x.opens_eq.1
  | next x _ rest => cases rest; exact x.opens_eq.1

theorem Session.openOrder (h : Session cap n cs r) :
    exists k, k <= n /\ opens cs = (List.range' 1 k).map Int32.ofNat /\
      (r.failed = false -> k = n) := by
  cases h with
  | noMemory => exact .intro 0 (.intro (Nat.zero_le _) (.intro rfl (by simp)))
  | stdin empty x => exact .intro 0 (.intro (Nat.zero_le _) (.intro (stdinOpens x) (fun _ => empty.symm)))
  | files _ x =>
    let .intro k (.intro bound (.intro eq all)) := x.files (by decide)
    change _ = _ ++ [] at eq
    rw [List.append_nil] at eq
    exact .intro k (.intro bound (.intro eq all))

def operand (view : Libraries.Arguments.View) (index : Int32) : Option (List UInt8) :=
  if index.toInt < 1 then none else view.words[index.toInt.toNat - 1]?

def openedWords (view : Libraries.Arguments.View) (cs : Calls) :=
  (opens cs).map (operand view)

/-- Includes unsuccessful opens and repeated filenames. An allocation
failure uses the empty prefix. No opening may name an absent operand. -/
theorem Session.operands {view : Libraries.Arguments.View} (h : Session cap view.words.length cs r)
    (size : view.words.length < 2^31) :
    exists k, k <= view.words.length /\
      openedWords view cs = (view.words.take k).map some /\
      (r.failed = false -> k = view.words.length) := by
  let .intro k (.intro le (.intro eq complete)) := h.openOrder
  refine .intro k (.intro le (.intro ?_ complete))
  rw [openedWords, eq]
  apply List.ext_getElem
  . simp [Nat.min_eq_left le]
  intro j hj _
  simp only [List.length_map, List.length_range'] at hj
  have lt : 1+j < 2^31 := by omega
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul, List.getElem_take, operand,
    Int32.toInt_ofNat_of_lt lt, Int.toNat_natCast,
    ite_eq_right (show Not (((1+j : Nat) : Int) < 1) by omega)]
  rw [show 1+j-1 = j by omega, List.getElem?_eq_getElem (by omega)]

end Gnosis.Verifier.Stream.Copy
