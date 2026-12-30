import Verifier.CopyReads

namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language

variable {p : Program} {block : Stmt} {z : Frame} {fd : Int32} {b : Bool}
  {cs tail : Calls} {r : Result} {cap i : Nat}

theorem pos32 {n : Nat} (lo : 0 < n) (hi : n < 2^31) : 0 < Int32.ofNat n := by
  rw [Int32.lt_iff_toInt_lt, Int32.toInt_ofNat_of_lt hi, Int32.toInt_zero]
  omega

theorem pathTest (h : decide (0 < Int32.ofNat z.i) = b) :
    Calculates hasPath (z.reading fd false) cs (.bool b) cs := by
  exact .gt32 (y := Int32.ofNat z.i) (.var rfl) h

theorem openPath (pos : 0 < Int32.ofNat z.i) :
    Runs p acquire (z.reading 0 true) (openFile (Int32.ofNat z.i) fd :: cs)
      (.continued (z.reading fd true)) cs := by
  apply Runs.branch (b := true) (more := openFile (Int32.ofNat z.i) fd :: cs)
  case he =>
    exact .gt32 (y := Int32.ofNat z.i) (.var rfl) (decide_eq_true pos)
  apply Runs.assign (v := .i32 fd)
  case update => rfl
  exact .call (.cons (.var rfl) .nil) rfl

theorem reportInput :
    Runs p failInput (z.reading fd b) (report (Int32.ofNat z.i) :: tail)
      (.continued (({z with bad := true} : Frame).reading fd b)) tail := by
  refine Runs.seq (Runs.discard (v := .unit) (rest := tail) ?_) ?_
  case refine_1 =>
    exact .call (.cons (.var rfl) .nil) rfl
  apply Runs.assign (v := .i32 1)
  case update => rfl
  exact .i32

theorem closeTest {code : Int32} :
    Calculates (.unary .i32LtZero (.stream .close [.var "input"])) (z.reading fd false)
      (closeFile fd code :: tail) (.bool (decide (code < 0))) tail := by
  exact .lt32 (y := code) (.call (.cons (.var rfl) .nil) rfl) rfl

theorem handleReadingUsing (client : Reader p block) {mid : Calls} {out : Frame} (bound : z.cap < 2^63)
    (valid : 0 <= fd) (reads : Protocol.Reading z.cap (Int32.ofNat z.i) fd cs mid r)
    (done : Runs p finish ((z.update r).reading fd false) mid
      (.continued (out.reading fd false)) tail) :
    Runs p (handleUsing block) (z.reading fd true) cs (.continued (out.reading fd false)) tail := by
  apply Runs.branch (b := false) (more := cs)
  case he =>
    exact .lt32 (y := fd) (.var rfl) (decide_eq_false (by
      rw [Int32.le_iff_toInt_le] at valid; rw [Int32.lt_iff_toInt_lt]; omega))
  exact Runs.seq (client (z := z) reads bound).runs done

theorem handleReading {mid : Calls} {out : Frame} (bound : z.cap < 2^63)
    (valid : 0 <= fd) (reads : Protocol.Reading z.cap (Int32.ofNat z.i) fd cs mid r)
    (done : Runs p finish ((z.update r).reading fd false) mid
      (.continued (out.reading fd false)) tail) :
    Runs p handleInput (z.reading fd true) cs (.continued (out.reading fd false)) tail :=
  handleReadingUsing referenceRead.reader bound valid reads done

theorem Protocol.Single.runsUsing (client : Reader p block) (h : Protocol.Single cap i cs tail r) (hc : z.cap = cap) (hi : z.i = i)
    (bound : cap < 2^63) (indexBound : i < 2^31) :
    exists fd active mid,
      Runs p acquire (z.reading 0 true) cs (.continued (z.reading fd true)) mid /\
      Runs p (handleUsing block) (z.reading fd true) mid
        (.continued ((z.update r).reading fd active)) tail := by
  subst cap
  induction h using Protocol.inputCases with
  | @stdin cs tail r reads =>
    refine .intro 0 (.intro false (.intro cs (.intro ?_ ?_)))
    case refine_1 =>
      apply Runs.branch (b := false) (more := cs)
      case he =>
        exact .gt32 (y := Int32.ofNat z.i) (.var rfl) (by rw [hi]; rfl)
      apply Runs.discard (v := .unit)
      exact .unit
    apply handleReadingUsing client bound (by decide) (by rw [hi]; exact reads)
    apply Runs.branch (b := false) (more := tail)
    case he => apply pathTest; simp [Frame.update, hi]
    apply Runs.discard (v := .unit)
    exact .unit
  | @missing i tail pos =>
    subst i
    refine .intro (-1) (.intro true (.intro _ (.intro (openPath (pos32 pos indexBound)) ?_)))
    apply Runs.branch (b := true) (more := report (Int32.ofNat z.i) :: tail)
    case he => exact .lt32 (y := -1) (.var rfl) rfl
    simp only [Frame.update, Bool.or_true, Bool.false_eq_true, ite_false]
    exact reportInput
  | @file i cs tail r fd pos valid reads =>
    subst i
    have hp := pos32 pos indexBound
    refine .intro fd (.intro false (.intro cs (.intro (openPath hp) ?_)))
    apply handleReadingUsing client bound valid reads
    apply Runs.branch (pathTest (z := z.update r) (decide_eq_true hp))
    apply Runs.branch (b := false) (more := tail)
    case he => exact closeTest
    apply Runs.discard (v := .unit)
    exact .unit
  | @closeError i cs tail r fd pos valid reads =>
    subst i
    have hp := pos32 pos indexBound
    refine .intro fd (.intro false (.intro cs (.intro (openPath hp) ?_)))
    apply handleReadingUsing client bound valid reads
    apply Runs.branch (pathTest (z := z.update r) (decide_eq_true hp))
    apply Runs.branch (b := true) (more := report (Int32.ofNat z.i) :: tail)
    case he => exact closeTest
    simp only [Frame.update, Result.fault, Bool.or_true]
    exact reportInput (z := z.update r)

theorem Protocol.Single.runs (h : Protocol.Single cap i cs tail r) (hc : z.cap = cap) (hi : z.i = i)
    (bound : cap < 2^63) (indexBound : i < 2^31) :
    exists fd active mid,
      Runs p acquire (z.reading 0 true) cs (.continued (z.reading fd true)) mid /\
      Runs p handleInput (z.reading fd true) mid
        (.continued ((z.update r).reading fd active)) tail :=
  Protocol.Single.runsUsing referenceRead.reader h hc hi bound indexBound

def Frame.advance (z : Frame) : Frame :=
  {z with i := z.i+1, left := z.left-1}

theorem Protocol.Single.bodyUsing (client : Reader p block) (h : Protocol.Single cap i cs tail r) (hc : z.cap = cap) (hi : z.i = i)
    (bound : cap < 2^63) (indexBound : i < 2^31) (left : 0 < z.left) :
    Runs p (filesUsing block) z.env cs (.continued (z.update r).advance.env) tail := by
  let .intro fd (.intro b (.intro mid (.intro start run))) := Protocol.Single.runsUsing client h hc hi bound indexBound
  let y := z.update r
  have active : 1 <= y.left := by
    simp only [y, Frame.update]
    split <;> omega
  apply Runs.slot (v := .i32 0) (more := cs)
    (r := .continued (y.advance.env.bind "input" (.i32 fd)))
  case he => exact .i32
  case check => rfl
  apply Runs.slot (v := .bool true) (more := cs)
    (r := .continued (y.advance.reading fd b))
  case he => exact .bool
  case check => rfl
  refine Runs.seq start (Runs.seq run (Runs.seq (Runs.assign (rest := tail)
    (v := .i32 (Int32.ofNat (y.i+1))) ?_ rfl) ?_))
  case refine_1 =>
    rw [Int32.ofNat_add]
    exact .add32 (.var rfl) .i32
  apply Runs.assign (v := .i32 (Int32.ofNat (y.left-1)))
  case update => rfl
  rw [Int32.ofNat_sub _ _ active]
  exact .sub32 (.var rfl) .i32

theorem Protocol.Single.body (h : Protocol.Single cap i cs tail r) (hc : z.cap = cap) (hi : z.i = i)
    (bound : cap < 2^63) (indexBound : i < 2^31) (left : 0 < z.left) :
    Runs p filesBody z.env cs (.continued (z.update r).advance.env) tail :=
  Protocol.Single.bodyUsing referenceRead.reader h hc hi bound indexBound left

theorem fileTest {count n : Nat} {bad : Bool} (h : decide (0 < Int32.ofNat n) = b) :
    Calculates fileCond (Frame.mk cap count i n bad).env cs (.bool b) cs := by
  exact .gt32 (y := Int32.ofNat n) (.var rfl) h

theorem Protocol.Sequence.iteratesUsing (client : Reader p block) {n : Nat} (h : Protocol.Sequence cap i n cs tail r)
    (bound : cap < 2^63) (indices : i+n < 2^31) (count : Nat) (bad : Bool) :
    exists j, Iterates p fileCond (filesUsing block) (Frame.mk cap count i n bad).env cs
      (Frame.mk cap count j 0 (bad || r.failed)).env tail := by
  induction h using Protocol.inputsInduction generalizing bad with
  | done i tail =>
    simp only [Bool.or_false]
    exact .intro i (Iterates.done (fileTest rfl))
  | @stop i n cs tail a input stop =>
    refine .intro (i+1) (Iterates.step (fileTest (decide_eq_true
      (pos32 (Nat.succ_pos n) (by omega)))) (Protocol.Single.bodyUsing client input rfl rfl bound (by omega)
        (Nat.succ_pos n)) ?_)
    simp only [Frame.advance, Frame.update, stop, ite_true]
    exact Iterates.done (fileTest rfl)
  | @next i n cs mid tail a b input keep _ ih =>
    let .intro j remaining := ih (by omega) (bad || a.failed)
    refine .intro j (Iterates.step (fileTest (decide_eq_true
      (pos32 (Nat.succ_pos n) (by omega)))) (Protocol.Single.bodyUsing client input rfl rfl bound (by omega)
        (Nat.succ_pos n)) ?_)
    simp only [Frame.advance, Frame.update, keep, Bool.false_eq_true, ite_false,
      Result.thenDo, <- Bool.or_assoc]
    exact remaining

theorem Protocol.Sequence.iterates {n : Nat} (h : Protocol.Sequence cap i n cs tail r)
    (bound : cap < 2^63) (indices : i+n < 2^31) (count : Nat) (bad : Bool) :
    exists j, Iterates p fileCond filesBody (Frame.mk cap count i n bad).env cs
      (Frame.mk cap count j 0 (bad || r.failed)).env tail :=
  Protocol.Sequence.iteratesUsing referenceRead.reader h bound indices count bad

theorem handle {mid : Calls} {out : Frame} (bound : z.cap < 2^63)
    (valid : 0 <= fd) (reads : Reads z.cap (Int32.ofNat z.i) fd cs mid r)
    (done : Runs p finish ((z.update r).reading fd false) mid
      (.continued (out.reading fd false)) tail) :
    Runs p handleInput (z.reading fd true) cs (.continued (out.reading fd false)) tail :=
  handleReading bound valid reads.proves done

theorem Input.runs (h : Input cap i cs tail r) (hc : z.cap = cap) (hi : z.i = i)
    (bound : cap < 2^63) (indexBound : i < 2^31) :
    exists fd active mid,
      Runs p acquire (z.reading 0 true) cs (.continued (z.reading fd true)) mid /\
      Runs p handleInput (z.reading fd true) mid
        (.continued ((z.update r).reading fd active)) tail :=
  Protocol.Single.runs h.proves hc hi bound indexBound

theorem Input.body (h : Input cap i cs tail r) (hc : z.cap = cap) (hi : z.i = i)
    (bound : cap < 2^63) (indexBound : i < 2^31) (left : 0 < z.left) :
    Runs p filesBody z.env cs (.continued (z.update r).advance.env) tail :=
  Protocol.Single.body h.proves hc hi bound indexBound left

theorem Inputs.iterates {n : Nat} (h : Inputs cap i n cs tail r)
    (bound : cap < 2^63) (indices : i+n < 2^31) (count : Nat) (bad : Bool) :
    exists j, Iterates p fileCond filesBody (Frame.mk cap count i n bad).env cs
      (Frame.mk cap count j 0 (bad || r.failed)).env tail :=
  Protocol.Sequence.iterates h.proves bound indices count bad

end Gnosis.Verifier.Stream.Copy
