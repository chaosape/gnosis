import Verifier.CopyWrites

namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language

variable {p : Program} {z endFrame : Frame} {fd : Int32} {n : Int64} {b : Bool}
  {cs mid tail : Calls} {off : Nat} {rem : Int64}

theorem readIteration
    (testStep : Runs p (.ite (.unary .i64SltZero (.var "n")) failInput (.discard .unit))
      (z.writing fd n 0 n) cs (.continued (endFrame.writing fd n 0 n)) mid)
    {final : Frame} {reading : Bool}
    (writes : Iterates p writeCond writeBody (endFrame.writing fd n 0 n (decide (0 < n))) mid
        (final.writing fd n off rem reading) tail) :
    Runs p readBody (z.reading fd true) (receive z.cap fd n :: cs)
      (.continued (final.reading fd reading)) tail := by
  let after := final.writing fd n off rem reading
  apply Runs.bind (v := .i64 n) (more := cs)
    (r := .continued ((final.reading fd reading).bind "n" (.i64 n)))
  case he =>
    exact .call (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil))) rfl
  apply Runs.slot (v := .i64 0) (more := cs)
    (r := .continued (((final.reading fd reading).bind "n" (.i64 n)).bind
      "offset" (.i64 (Int64.ofNat off))))
  case he => exact .i64
  case check => rfl
  apply Runs.slot (v := .i64 n) (more := cs) (r := .continued after)
  case he => exact .var rfl
  case check => rfl
  refine Runs.seq testStep (Runs.seq ?_ writes.runs)
  apply Runs.assign (v := .bool (decide (0 < n)))
  case update => rfl
  exact .gt64 (y := n) (.var rfl) rfl

theorem readOk (nonneg : 0 <= n) :
    Runs p (.ite (.unary .i64SltZero (.var "n")) failInput (.discard .unit))
      (z.writing fd n 0 n) cs (.continued (z.writing fd n 0 n)) cs := by
  apply Runs.branch (b := false) (more := cs)
  case he =>
    exact .lt64 (y := n) (.var rfl) (decide_eq_false (by
      rw [Int64.le_iff_toInt_le] at nonneg; rw [Int64.lt_iff_toInt_lt]; omega))
  apply Runs.discard (v := .unit)
  exact .unit

theorem readingTest :
    Calculates (.var "reading") (z.reading fd b) cs (.bool b) cs := by
  exact .var rfl

theorem readError :
    Runs p readBody (z.reading fd true)
      (receive z.cap fd (-1) :: report (Int32.ofNat z.i) :: tail)
      (.continued (({z with bad := true} : Frame).reading fd false)) tail := by
  let final := {z with bad := true}
  apply readIteration (endFrame := final) (mid := tail) (off := 0) (rem := -1)
  case writes => exact Iterates.done (pendingTest rfl)
  apply Runs.branch (b := true) (more := report (Int32.ofNat z.i) :: tail)
  case he => exact .lt64 (y := -1) (.var rfl) rfl
  refine Runs.seq (Runs.discard (v := .unit) (rest := tail) ?_) ?_
  case refine_1 =>
    exact .call (.cons (.var rfl) .nil) rfl
  apply Runs.assign (v := .i32 1)
  case update => rfl
  exact .i32

theorem Protocol.Reading.iterates {cap : Nat} {i : Int32} {r : Result}
    (h : Protocol.Reading cap i fd cs tail r) (hc : z.cap = cap) (hi : Int32.ofNat z.i = i)
    (bound : cap < 2^63) :
    Iterates p (.var "reading") readBody (z.reading fd true) cs
      ((z.update r).reading fd false) tail := by
  subst cap i
  induction h using Protocol.readInduction with
  | eof tail =>
    apply Iterates.step readingTest (mid := z.reading fd false) (more := tail)
    case tail => simp [Frame.update]; exact Iterates.done readingTest
    exact readIteration (n := 0) (readOk (by decide)) (off := 0) (rem := 0)
      (Iterates.done (pendingTest rfl))
  | error tail =>
    apply Iterates.step readingTest readError
    simp [Frame.update]; exact Iterates.done readingTest
  | @abort bs cs tail out pending pos le ne drain =>
    have d := drain.iterates (p := p) (z := z) (fd := fd) (n := Int64.ofNat bs.length)
      (by omega)
    simp only [ne, ite_false] at d
    have hp := positive pos (by omega)
    have nonneg : 0 <= Int64.ofNat bs.length := by
      rw [Int64.le_iff_toInt_le]; rw [Int64.lt_iff_toInt_lt] at hp; omega
    have body := readIteration (p := p) (z := z) (fd := fd) (cs := cs) (readOk nonneg)
      (final := z.abort) (off := 0+bs.length-pending.length) (rem := 0) (reading := false)
      (tail := tail) (by rw [decide_eq_true hp]; exact d)
    refine Iterates.step readingTest body ?_
    simp only [Frame.update, Bool.or_true, ite_true]
    exact Iterates.done readingTest
  | @more bs cs mid tail out r pos le drain _ ih =>
    have d := drain.iterates (p := p) (z := z) (fd := fd) (n := Int64.ofNat bs.length)
      (by omega)
    simp only [ite_true] at d
    have hp := positive pos (by omega)
    have nonneg : 0 <= Int64.ofNat bs.length := by
      rw [Int64.le_iff_toInt_le]; rw [Int64.lt_iff_toInt_lt] at hp; omega
    refine Iterates.step readingTest ?_ ih
    exact readIteration (readOk nonneg) (off := 0+bs.length) (rem := 0)
      (by rw [decide_eq_true hp]; exact d)

theorem Reads.iterates {cap : Nat} {i : Int32} {r : Result}
    (h : Reads cap i fd cs tail r) (hc : z.cap = cap) (hi : Int32.ofNat z.i = i)
    (bound : cap < 2^63) :
    Iterates p (.var "reading") readBody (z.reading fd true) cs
      ((z.update r).reading fd false) tail :=
  Protocol.Reading.iterates h.proves hc hi bound

end Gnosis.Verifier.Stream.Copy
