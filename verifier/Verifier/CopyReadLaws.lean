import Verifier.CopyControl

/-! Local read and write obligations for the full control induction.
There is no induction on a read sequence or a write sequence here. -/
namespace Gnosis.Verifier.Stream.Copy.Control
open Gnosis.Language hiding Node
open Gnosis.Libraries.Control (Script)
open ControlPlan (Route Routes Piece means Valid)
open WriteInduction (Params readStart readEnd)
open Protocol (Node Layer)

variable {d : Strategy} {cap : Nat} {p : Program} {z : Frame} {J : Type} {a : Node} {b : J -> Node}
  {rs : (i : Layer) -> Routes (source d cap) J i} {fd : Int32} {cs tail : Calls}

theorem checkRoute {r : Path d cap J ((source d cap).script a.layer)}
    (mem : List.Mem r (rs a.layer))
    (ok : forall w x, beginAt d cap w a x -> means (machine d cap p) b (endAt d w a) r.pieces x) :
    Valid (machine d cap p) rs b a := by
  intro l w x h
  let .intro e ready := h
  subst l
  exact .intro r (.intro mem (ok w x ready))

theorem firstRoute {r : Path d cap J ((source d cap).script a.layer)}
    {tail : Routes (source d cap) J a.layer} (eq : rs a.layer = r :: tail)
    (ok : forall w x, beginAt d cap w a x -> means (machine d cap p) b (endAt d w a) r.pieces x) :
    Valid (machine d cap p) rs b a :=
  checkRoute (r := r) (by rw [eq]; exact .head _) ok

private theorem writePass (ok : d.Laws p) {w : Params} {off : Nat} {bs : Data} {y : Point}
    (pos : 0 < bs.length) (bound : off + bs.length < 2^63)
    (inv : d.invariant w.n off bs.length)
    (h : Flow.Run (Step p) (script d.block) (d.start w off bs cs) y) :
    Flow.Run (marked p d.watch) d.pass (d.start w off bs cs) y := by
  have guard : Step p (.repeatWhile writeCond) (d.start w off bs cs)
      (d.start w off bs cs) :=
    .again (pendingTest (decide_eq_true (positive pos (by omega)))).quoted
  have seen : d.watch writeCond (d.start w off bs cs) := by
    simp only [Strategy.watch, ite_true]
    exact .intro w (.intro off (.intro bs (.intro cs (.intro rfl (.intro pos (.intro bound inv))))))
  exact Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (.intro guard seen)) (ordinary ok.plain h)))

theorem blocked (ok : d.Laws p) {off : Nat} {bs : Data} {r : Int64} (pos : 0 < bs.length) (bad : r <= 0) :
    Valid (machine d cap p) ((plans d cap).base true) ControlPlan.noChild
      (.drain off bs (send off bs.length r :: report 0 :: tail) tail [] bs) := by
  refine firstRoute rfl ?_
  intro w x h
  let .intro bound (.intro inv eq) := h
  subst x
  refine .intro ok.straight (.intro (Strategy.finish d w off bs bs tail)
    (.intro (writePass ok (w := w) pos bound inv ?_) rfl))
  have ne : Not (bs = []) := by intro e; subst bs; contradiction
  simp only [Strategy.finish, ne, ite_false, Nat.add_sub_cancel]
  exact ok.blocked (w := w) bad bound inv

theorem emitted (ok : d.Laws p) {off k : Nat} {bs out pending : Data} (pos : 0 < k) (le : k <= bs.length) :
    Valid (machine d cap p) ((plans d cap).next false)
      (fun _ => .drain (off+k) (bs.drop k) cs tail out pending)
      (.drain off bs (send off bs.length (Int64.ofNat k) :: cs) tail (bs.take k ++ out) pending) := by
  refine firstRoute rfl ?_
  intro w x h
  let .intro bound (.intro inv eq) := h
  subst x
  have len : off+k+(bs.drop k).length = off+bs.length := by rw [List.length_drop]; omega
  have step := ok.positive (w := w) (cs := cs) pos le bound inv
  refine .intro ok.straight (.intro (d.start w (off+k) (bs.drop k) cs)
    (.intro (writePass ok (w := w) (bs := bs) (by omega) bound inv step.1)
      (.intro w (.intro (.intro rfl (.intro (by omega) (.intro step.2 rfl))) ?_))))
  intro y post
  change y = Strategy.finish d w (off+k) (bs.drop k) pending tail at post
  change y = Strategy.finish d w off bs pending tail
  simpa only [Strategy.finish, len] using post

private theorem headStraight : Flow.Uniform.Straight readHead :=
  .intro trivial WriteInduction.blocks.1

private theorem readStep {n : Int64} {endFrame : Frame}
    (testStep : Runs p (.ite (.unary .i64SltZero (.var "n")) failInput (.discard .unit))
      (z.writing fd n 0 n) cs (.continued (endFrame.writing fd n 0 n)) tail) :
    Flow.Run (marked p d.watch) readHead
      (.continued (z.reading fd true), receive z.cap fd n :: cs)
      (.continued (endFrame.writing fd n 0 n (decide (0 < n))), tail) :=
  Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (.intro (Step.again readingTest.quoted)
    (show d.watch (.var "reading") (.continued (z.reading fd true), _) from
      .intro rfl (.intro z (.intro fd (.intro _ rfl))))))
    (ordinary rfl (readFront testStep))))

private theorem noBytes {n : Int64} {endFrame : Frame} {result : Point -> Prop}
    (done : decide (0 < n) = false)
    (testStep : Runs p (.ite (.unary .i64SltZero (.var "n")) failInput (.discard .unit))
      (z.writing fd n 0 n) cs (.continued (endFrame.writing fd n 0 n)) tail)
    (ok : result (.continued (endFrame.reading fd false), tail)) :
    means (machine d cap p) b result [.block readHead, .block readEnd]
      (.continued (z.reading fd true), receive z.cap fd n :: cs) := by
  have step := readStep (d := d) testStep
  rw [done] at step
  exact .intro headStraight (.intro _ (.intro step (.intro WriteInduction.blocks.2
    (.intro _ (.intro (ordinary (s := readEnd) rfl (readBack (n := n) (off := 0) (rem := n)
      (Flow.atom.mpr (Step.exit (pendingTest done).quoted)))) ok)))))

theorem eof {c : Nat} {i : Int32} :
    Valid (machine d cap p) ((plans d cap).base false) ControlPlan.noChild
      (.reads c i fd (receive c fd 0 :: tail) tail {}) := by
  refine firstRoute rfl ?_
  intro w x h
  let .intro hc (.intro _ (.intro _ eq)) := h
  subst x c
  apply noBytes (n := 0) rfl (readOk (by decide))
  simp [endAt, Frame.update]

theorem readFailure {c : Nat} {i : Int32} :
    Valid (machine d cap p) ((plans d cap).next true) (fun _ => Protocol.origin)
      (.reads c i fd (receive c fd (-1) :: report i :: tail) tail {failed := true}) := by
  refine firstRoute rfl ?_
  intro w x h
  let .intro hc (.intro hi (.intro _ eq)) := h
  subst x c i
  apply noBytes (n := -1) rfl readNegative
  simp [endAt, Frame.update]

private theorem positiveBytes (ok : d.Laws p) {bs out pending : Data} {ps : List (Piece Instruction J)}
    {result : Point -> Prop} {j : J}
    (child : b j = .drain 0 bs cs tail out pending) (pos : 0 < bs.length) (bound : bs.length < 2^63)
    (next : means (machine d cap p) b result ps
      (.continued (if pending = [] then z.reading fd true else z.abort.reading fd false), tail)) :
    means (machine d cap p) b result (.block readHead :: .child j .drain :: .block readEnd :: ps)
      (.continued (z.reading fd true), receive z.cap fd (Int64.ofNat bs.length) :: cs) := by
  have hp := positive pos bound
  have nonneg : 0 <= Int64.ofNat bs.length := by
    rw [Int64.le_iff_toInt_le]; rw [Int64.lt_iff_toInt_lt] at hp; omega
  let w := Params.mk z fd (Int64.ofNat bs.length)
  have front := readStep (d := d) (p := p) (z := z) (fd := fd) (cs := cs) (readOk nonneg)
  rw [decide_eq_true hp] at front
  refine .intro headStraight (.intro _ (.intro front (.intro w (.intro ?_ ?_))))
  . rw [child]
    refine .intro rfl (.intro (by omega) (.intro (ok.init _) ?_))
    simp only [Strategy.start, ok.zero, w]
  intro y post
  rw [child] at post
  change y = Strategy.finish d w 0 bs pending tail at post
  subst y
  refine .intro WriteInduction.blocks.2 (.intro _ (.intro ?_ next))
  apply ordinary (s := readEnd) rfl
  unfold Strategy.finish
  split
  . exact readBack (off := d.cursor (0 + bs.length)) (rem := 0) (n := Int64.ofNat bs.length)
      (Flow.atom.mpr (Step.exit (pendingTest rfl).quoted))
  . exact readBack (off := d.cursor (0 + bs.length - pending.length)) (rem := 0) (n := Int64.ofNat bs.length)
      (Flow.atom.mpr (Step.exit (pendingTest rfl).quoted))

theorem abort (ok : d.Laws p) {c : Nat} {i : Int32} {bs out pending : Data}
    (pos : 0 < bs.length) (le : bs.length <= c) (ne : Not (pending = [])) :
    Valid (machine d cap p) ((plans d cap).next false) (fun _ => .drain 0 bs cs tail out pending)
      (.reads c i fd (receive c fd (Int64.ofNat bs.length) :: cs) tail
        {received := bs, accepted := out, pending, failed := true, stopped := true}) := by
  refine firstRoute rfl ?_
  intro w x h
  let .intro hc (.intro _ (.intro bound eq)) := h
  subst x c
  refine positiveBytes ok (j := ()) (out := out) (pending := pending) (tail := tail)
    (bs := bs) (ps := []) rfl pos (by omega) ?_
  simp [ne, means, endAt, Frame.update, Frame.abort]

theorem more (ok : d.Laws p) {c : Nat} {i : Int32} {bs out : Data} {mid : Calls} {r : Result}
    (pos : 0 < bs.length) (le : bs.length <= c) :
    Valid (machine d cap p) (plans d cap).join
      (ControlPlan.children (.drain 0 bs cs mid out []) (.reads c i fd mid tail r))
      (.reads c i fd (receive c fd (Int64.ofNat bs.length) :: cs) tail (r.push bs out)) := by
  refine firstRoute rfl ?_
  intro w x h
  let .intro hc (.intro hi (.intro bound eq)) := h
  subst x c i
  refine positiveBytes ok (j := false) (out := out) (pending := []) (tail := mid)
    (bs := bs) (ps := [.child true .reads]) rfl pos (by omega) ?_
  exact .intro w (.intro (.intro rfl (.intro rfl (.intro rfl (.intro bound rfl))))
    (fun _ post => post))

end Gnosis.Verifier.Stream.Copy.Control
