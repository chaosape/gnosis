import Verifier.CopyWrites

namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language

variable {p : Program} {z endFrame : Frame} {fd : Int32} {n : Int64} {b : Bool}
  {cs mid tail : Calls} {off : Nat} {rem : Int64}

theorem readFront
    (testStep : Runs p (.ite (.unary .i64SltZero (.var "n")) failInput (.discard .unit))
      (z.writing fd n 0 n) cs (.continued (endFrame.writing fd n 0 n)) mid) :
    Flow.Run (Step p) WriteInduction.readStart
      (.continued (z.reading fd true), receive z.cap fd n :: cs)
      (.continued (endFrame.writing fd n 0 n (decide (0 < n))), mid) := by
  have call : Calculates (.stream .read [.var "input", .var "buffer", .var "capacity"])
      (z.reading fd true) (receive z.cap fd n :: cs) (.i64 n) cs :=
    .call (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil))) rfl
  let localN := (z.reading fd true).bind "n" (.i64 n)
  have offset : Calculates (.i64Lit 0) localN cs (.i64 0) cs := .i64
  have pending : Calculates (.var "n") (localN.bind "offset" (.i64 0)) cs (.i64 n) cs := .var rfl
  have update : Calculates (.unary .i64SgtZero (.var "n")) (endFrame.writing fd n 0 n) mid
      (.bool (decide (0 < n))) mid := .gt64 (y := n) (.var rfl) rfl
  refine Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.bind call.quoted)) ?_))
  refine Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.slot offset.quoted rfl)) ?_))
  refine Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.slot pending.quoted rfl)) ?_))
  exact Flow.seq.mpr (.intro _ (.intro testStep
    (Flow.atom.mpr (Step.assign update.quoted ((Local.write_iff ..).mpr rfl)))))

theorem readBack {m : Point} {reading : Bool}
    (exit : Flow.Run (Step p) (.atom (.exit writeCond (.discard .unit))) m
      (.continued (z.writing fd n off rem reading), tail)) :
    Flow.Run (Step p) WriteInduction.readEnd m (.continued (z.reading fd reading), tail) := by
  refine Flow.seq.mpr (.intro _ (.intro exit ?_))
  refine Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.leave (r := .continued _))) ?_))
  exact Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.leave (r := .continued _))) (Flow.atom.mpr (Step.leave (r := .continued _)))))

open Gnosis.Libraries.Control (Script)
open WriteInduction (readStart readEnd)

def stageRead (block : Stmt) : Script Instruction :=
  .seq readStart (.seq (.loop (.seq (.atom (.repeatWhile writeCond)) (script block))) readEnd)

theorem groupRead (block : Stmt) :
    Flow.associate (stageRead block) = Flow.associate (script (readWith block)) := rfl

variable {block : Stmt}

theorem readIterationWith
    (testStep : Runs p (.ite (.unary .i64SltZero (.var "n")) failInput (.discard .unit))
      (z.writing fd n 0 n) cs (.continued (endFrame.writing fd n 0 n)) mid)
    {final : Frame} {reading : Bool}
    (writes : Iterates p writeCond block (endFrame.writing fd n 0 n (decide (0 < n))) mid
        (final.writing fd n off rem reading) tail) :
    Runs p (readWith block) (z.reading fd true) (receive z.cap fd n :: cs)
      (.continued (final.reading fd reading)) tail := by
  let .intro m (.intro path exit) := Flow.seq.mp writes
  unfold Runs
  rw [<- Flow.associated, <- groupRead, Flow.associated]
  exact Flow.seq.mpr (.intro _ (.intro (readFront testStep)
    (Flow.seq.mpr (.intro m (.intro path (readBack exit))))))

theorem readIteration
    (testStep : Runs p (.ite (.unary .i64SltZero (.var "n")) failInput (.discard .unit))
      (z.writing fd n 0 n) cs (.continued (endFrame.writing fd n 0 n)) mid)
    {final : Frame} {reading : Bool}
    (writes : Iterates p writeCond writeBody (endFrame.writing fd n 0 n (decide (0 < n))) mid
        (final.writing fd n off rem reading) tail) :
    Runs p readBody (z.reading fd true) (receive z.cap fd n :: cs)
      (.continued (final.reading fd reading)) tail :=
  readIterationWith testStep writes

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

theorem emptyReadWith (done : decide (0 < n) = false)
    (testStep : Runs p (.ite (.unary .i64SltZero (.var "n")) failInput (.discard .unit))
      (z.writing fd n 0 n) cs (.continued (endFrame.writing fd n 0 n)) tail) :
    Runs p (readWith block) (z.reading fd true) (receive z.cap fd n :: cs)
      (.continued (endFrame.reading fd false)) tail := by
  have first := readFront testStep
  rw [done] at first
  unfold Runs
  rw [<- Flow.associated, <- groupRead, Flow.associated]
  let inner : WriteInduction.BodyCode Instruction :=
    .mk (Flow.PathWitness.number (stageRead block)) (.seq (.atom (.repeatWhile writeCond)) (script block))
  exact WriteInduction.skipAt inner WriteInduction.readStart WriteInduction.readEnd
    Joint.point_injective (Flow.PathWitness.separates (stageRead block))
    WriteInduction.blocks.1 WriteInduction.blocks.2 first
    (readBack (n := n) (off := 0) (rem := n) (Flow.atom.mpr (Step.exit (pendingTest done).quoted)))

theorem emptyRead (done : decide (0 < n) = false)
    (testStep : Runs p (.ite (.unary .i64SltZero (.var "n")) failInput (.discard .unit))
      (z.writing fd n 0 n) cs (.continued (endFrame.writing fd n 0 n)) tail) :
    Runs p readBody (z.reading fd true) (receive z.cap fd n :: cs)
      (.continued (endFrame.reading fd false)) tail :=
  emptyReadWith done testStep

theorem readNegative :
    Runs p (.ite (.unary .i64SltZero (.var "n")) failInput (.discard .unit))
      (z.writing fd (-1) 0 (-1)) (report (Int32.ofNat z.i) :: tail)
      (.continued (({z with bad := true} : Frame).writing fd (-1) 0 (-1))) tail := by
  apply Runs.branch (b := true) (more := report (Int32.ofNat z.i) :: tail)
  case he => exact .lt64 (y := -1) (.var rfl) rfl
  refine Runs.seq (Runs.discard (v := .unit) (rest := tail) ?_) ?_
  case refine_1 =>
    exact .call (.cons (.var rfl) .nil) rfl
  apply Runs.assign (v := .i32 1)
  case update => rfl
  exact .i32

theorem readErrorWith :
    Runs p (readWith block) (z.reading fd true)
      (receive z.cap fd (-1) :: report (Int32.ofNat z.i) :: tail)
      (.continued (({z with bad := true} : Frame).reading fd false)) tail := by
  let final := {z with bad := true}
  apply emptyReadWith (endFrame := final) (n := -1) rfl
  exact readNegative

theorem readError :
    Runs p readBody (z.reading fd true)
      (receive z.cap fd (-1) :: report (Int32.ofNat z.i) :: tail)
      (.continued (({z with bad := true} : Frame).reading fd false)) tail :=
  readErrorWith

/-- A positive read uses the nested R proof, including the final false
write guard. The outer loop distinguishes a drained and an aborted read. -/
theorem positiveRead {bs out pending : Data} (pos : 0 < bs.length)
    (bound : bs.length < 2^63) (h : Protocol.Drains 0 bs cs tail out pending) :
    Runs p readBody (z.reading fd true) (receive z.cap fd (Int64.ofNat bs.length) :: cs)
      (.continued (if pending = [] then z.reading fd true else z.abort.reading fd false)) tail := by
  have hp := positive pos bound
  have nonneg : 0 <= Int64.ofNat bs.length := by
    rw [Int64.le_iff_toInt_le]; rw [Int64.lt_iff_toInt_lt] at hp; omega
  have front := readFront (p := p) (z := z) (fd := fd) (cs := cs) (readOk nonneg)
  rw [decide_eq_true hp] at front
  apply WriteInduction.composed (w := .mk z fd (Int64.ofNat bs.length)) h (by omega) front
  unfold WriteInduction.finish
  split
  . exact readBack (off := 0 + bs.length) (rem := 0) (n := Int64.ofNat bs.length)
      (Flow.atom.mpr (Step.exit (pendingTest rfl).quoted))
  . exact readBack (off := 0 + bs.length - pending.length) (rem := 0) (n := Int64.ofNat bs.length)
      (Flow.atom.mpr (Step.exit (pendingTest rfl).quoted))

def PositiveRead (p : Program) (block : Stmt) : Prop :=
  forall {z : Frame} {fd : Int32} {bs out pending : Data} {cs tail : Calls},
    0 < bs.length -> bs.length <= z.cap -> z.cap < 2^63 ->
    Protocol.Drains 0 bs cs tail out pending ->
    Runs p (readWith block) (z.reading fd true) (receive z.cap fd (Int64.ofNat bs.length) :: cs)
      (.continued (if pending = [] then z.reading fd true else z.abort.reading fd false)) tail

theorem referenceRead : PositiveRead p writeBody := by
  intro _ _ _ _ _ _ _ pos le bound drain
  exact positiveRead pos (by omega) drain

theorem Protocol.Reading.iteratesWith (client : PositiveRead p block) {cap : Nat} {i : Int32} {r : Result}
    (h : Protocol.Reading cap i fd cs tail r) (hc : z.cap = cap) (hi : Int32.ofNat z.i = i)
    (bound : cap < 2^63) :
    Iterates p (.var "reading") (readWith block) (z.reading fd true) cs
      ((z.update r).reading fd false) tail := by
  subst cap i
  induction h using Protocol.readInduction with
  | eof tail =>
    apply Iterates.step readingTest (mid := z.reading fd false) (more := tail)
    case tail => simp [Frame.update]; exact Iterates.done readingTest
    exact emptyReadWith (n := 0) rfl (readOk (by decide))
  | error tail =>
    apply Iterates.step readingTest readErrorWith
    simp [Frame.update]; exact Iterates.done readingTest
  | @abort bs cs tail out pending pos le ne drain =>
    have body := client (z := z) (fd := fd) pos le bound drain
    rw [ite_eq_right ne] at body
    refine Iterates.step readingTest body ?_
    simp only [Frame.update, Bool.or_true, ite_true]
    exact Iterates.done readingTest
  | @more bs cs mid tail out r pos le drain _ ih =>
    have body := client (z := z) (fd := fd) pos le bound drain
    rw [ite_eq_left rfl] at body
    exact Iterates.step readingTest body ih

def Reader (p : Program) (reader : Stmt) : Prop :=
  forall {z : Frame} {fd : Int32} {cs tail : Calls} {r : Result},
    Protocol.Reading z.cap (Int32.ofNat z.i) fd cs tail r -> z.cap < 2^63 ->
    Iterates p (.var "reading") reader (z.reading fd true) cs
      ((z.update r).reading fd false) tail

theorem PositiveRead.reader (client : PositiveRead p block) : Reader p (readWith block) :=
  fun h bound => Protocol.Reading.iteratesWith client h rfl rfl bound

theorem Protocol.Reading.iterates {cap : Nat} {i : Int32} {r : Result}
    (h : Protocol.Reading cap i fd cs tail r) (hc : z.cap = cap) (hi : Int32.ofNat z.i = i)
    (bound : cap < 2^63) :
    Iterates p (.var "reading") readBody (z.reading fd true) cs
      ((z.update r).reading fd false) tail :=
  Protocol.Reading.iteratesWith referenceRead h hc hi bound

theorem Reads.iterates {cap : Nat} {i : Int32} {r : Result}
    (h : Reads cap i fd cs tail r) (hc : z.cap = cap) (hi : Int32.ofNat z.i = i)
    (bound : cap < 2^63) :
    Iterates p (.var "reading") readBody (z.reading fd true) cs
      ((z.update r).reading fd false) tail :=
  Protocol.Reading.iterates h.proves hc hi bound

end Gnosis.Verifier.Stream.Copy
