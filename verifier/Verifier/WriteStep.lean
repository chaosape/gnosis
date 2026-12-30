import Verifier.CopyProgram

namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language

theorem positive {n : Nat} (lo : 0 < n) (hi : n < 2^63) : 0 < Int64.ofNat n := by
  rw [Int64.lt_iff_toInt_lt, Int64.toInt_ofNat_of_lt hi, Int64.toInt_zero]
  omega

variable {p : Program} {z : Frame} {fd : Int32} {n : Int64} {off : Nat} {cs : Calls}

theorem pendingTest {a : Int64} {b : Bool} {readFlag : Bool}
    (h : decide (0 < a) = b) :
    Calculates writeCond (z.writing fd n off a readFlag) cs (.bool b) cs := by
  exact .gt64 (y := a) (.var rfl) h

theorem writeStep {bs : Data} {k : Nat}
    (pos : 0 < k) (le : k <= bs.length) (bound : bs.length < 2^63) :
    Runs p writeBody (z.writing fd n off (Int64.ofNat bs.length))
      (send off bs.length (Int64.ofNat k) :: cs)
      (.continued (z.writing fd n (off+k) (Int64.ofNat (bs.drop k).length))) cs := by
  have hp := positive pos (by omega)
  rw [List.length_drop, Int64.ofNat_sub _ _ le]
  apply Runs.bind (v := .i64 (Int64.ofNat k)) (more := cs)
    (r := .continued ((z.writing fd n (off+k) (Int64.ofNat bs.length - Int64.ofNat k)).bind
      "k" (.i64 (Int64.ofNat k))))
  case he =>
    exact .call (.cons .i32 (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil)))) rfl
  apply Runs.branch (b := true) (more := cs)
  case he =>
    exact .gt64 (y := Int64.ofNat k) (.var rfl) (decide_eq_true hp)
  apply Runs.seq (more := cs) (mid := (z.writing fd n (off+k) (Int64.ofNat bs.length)).bind
     "k" (.i64 (Int64.ofNat k)))
  case first =>
    apply Runs.assign (v := .i64 (Int64.ofNat (off + k)))
    case update => rfl
    rw [Int64.ofNat_add]
    exact .add64 (.var rfl) (.var rfl)
  apply Runs.assign (v := .i64 (Int64.ofNat bs.length - Int64.ofNat k))
  case update => rfl
  exact .sub64 (.var rfl) (.var rfl)

theorem writeStop {bs : Data} {r : Int64} (bad : r <= 0) :
    Runs p writeBody (z.writing fd n off (Int64.ofNat bs.length))
      (send off bs.length r :: report 0 :: cs)
      (.continued (z.abort.writing fd n off 0 false)) cs := by
  apply Runs.bind (v := .i64 r) (more := report 0 :: cs)
    (r := .continued ((z.abort.writing fd n off 0 false).bind "k" (.i64 r)))
  case he =>
    exact .call (.cons .i32 (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil)))) rfl
  apply Runs.branch (b := false) (more := report 0 :: cs)
  case he =>
    exact .gt64 (y := r) (.var rfl) (decide_eq_false (by
      rw [Int64.le_iff_toInt_le] at bad; rw [Int64.lt_iff_toInt_lt]; omega))
  refine Runs.seq (Runs.discard (v := .unit) (rest := cs) ?_) ?_
  case refine_1 =>
    exact .call (.cons .i32 .nil) rfl
  refine Runs.seq (Runs.assign (v := .i32 1) (rest := cs) ?_ rfl) ?_
  case refine_1 => exact .i32
  refine Runs.seq (Runs.assign (v := .i64 0) (rest := cs) ?_ rfl) ?_
  case refine_1 => exact .i64
  refine Runs.seq (Runs.assign (v := .bool false) (rest := cs) ?_ rfl) ?_
  case refine_1 => exact .bool
  apply Runs.assign (v := .i32 1)
  case update => rfl
  exact .i32

end Gnosis.Verifier.Stream.Copy
