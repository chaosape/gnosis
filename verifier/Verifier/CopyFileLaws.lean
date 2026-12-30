import Verifier.CopyReadLaws

/-! Local transitions for one input. Opening a file, entering the read
loop, closing the file and updating the argument cursor are separate
blocks. A missing file bypasses both reading and closing. -/
namespace Gnosis.Verifier.Stream.Copy.Control
open Gnosis.Language hiding Node
open Gnosis.Libraries.Control (Script)
open ControlPlan (Route Routes Piece means Valid)
open WriteInduction (Params readStart readEnd)
open Protocol (Node Layer)

variable {watch : Assertion} {d : Strategy} {cap c i : Nat} {p : Program} {z : Frame} {fd : Int32} {cs tail : Calls}
  {r : Result} {w : Params} {J : Type} {b : J -> Node}

private theorem setupStep
    (h : Runs p acquire (z.reading 0 true) cs (.continued (z.reading fd true)) tail) :
    Flow.Run (marked p watch) setup (.continued z.env, cs) (.continued (z.reading fd true), tail) := by
  apply ordinary (s := setup) rfl
  have input : Calculates (.i32Lit 0) z.env cs (.i32 0) cs := .i32
  have reading : Calculates (.boolLit true) (z.env.bind "input" (.i32 0)) cs (.bool true) cs := .bool
  exact Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.slot input.quoted rfl))
    (Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.slot reading.quoted rfl)) h)))))

private theorem advanceStep {active : Bool} (left : 0 < z.left) :
    Flow.Run (marked p watch) advance (.continued ((z.update r).reading fd active), tail)
      (.continued (z.update r).advance.env, tail) := by
  apply ordinary (s := advance) rfl
  let y := z.update r
  have pos : 1 <= y.left := by
    simp only [y, Frame.update]
    split <;> omega
  let env := ({ y with i := y.i+1 } : Frame).reading fd active
  have index : Calculates (.binary .i32Add (.var "index") (.i32Lit 1)) (y.reading fd active)
      tail (.i32 (Int32.ofNat (y.i+1))) tail := by
    rw [Int32.ofNat_add]
    exact .add32 (.var rfl) .i32
  have count : Calculates (.binary .i32Sub (.var "left") (.i32Lit 1)) env tail
      (.i32 (Int32.ofNat (y.left-1))) tail := by
    rw [Int32.ofNat_sub _ _ pos]
    exact .sub32 (.var rfl) .i32
  refine Flow.seq.mpr (.intro (.continued env, tail)
    (.intro (Flow.atom.mpr (Step.assign index.quoted ((Local.write_iff ..).mpr rfl))) ?_))
  refine Flow.seq.mpr (.intro (.continued (y.advance.reading fd active), tail)
    (.intro (Flow.atom.mpr (Step.assign count.quoted ((Local.write_iff ..).mpr rfl))) ?_))
  exact Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.leave (r := .continued _))) (Flow.atom.mpr (Step.leave (r := .continued _)))))

private theorem prep : Flow.Uniform.Straight setup := by
  simp [Flow.Uniform.Straight, setup, acquire, script]

private theorem update : Flow.Uniform.Straight advance := by
  simp [Flow.Uniform.Straight, advance]

private theorem closing : Flow.Uniform.Straight close := by
  simp [Flow.Uniform.Straight, close, finish, failInput, script]

private theorem openedAt {mid rest : Calls} {q : Result} (bound : w.frame.cap < 2^63)
    (left : 0 < w.frame.left) (valid : 0 <= fd)
    (acq : Runs p acquire (w.frame.reading 0 true) cs (.continued (w.frame.reading fd true)) mid)
    (done : Runs p finish ((w.frame.update q).reading fd false) rest
      (.continued ((w.frame.update r).reading fd false)) tail) :
    means (machine d cap p) (fun _ => .reads w.frame.cap (Int32.ofNat w.frame.i) fd mid rest q)
      (endAt d w (.input w.frame.cap w.frame.i cs tail r)) (opened (d := d) (cap := cap) ()).pieces
      (.continued w.frame.env, cs) := by
  have test : Calculates (.unary .i32LtZero (.var "input"))
      (w.frame.reading fd true) mid (.bool false) mid :=
    .lt32 (y := fd) (.var rfl) (decide_eq_false (by
      rw [Int32.le_iff_toInt_le] at valid; rw [Int32.lt_iff_toInt_lt]; omega))
  refine .intro prep (.intro _ (.intro (setupStep acq) (.intro trivial
    (.intro _ (.intro (Flow.atom.mpr (Step.branch test.quoted)) (.intro w (.intro
      (.intro rfl (.intro rfl (.intro rfl (.intro bound rfl)))) ?_)))))))
  intro y post
  change y = (.continued ((w.frame.update q).reading fd false), rest) at post
  subst y
  refine .intro closing (.intro (.continued ((w.frame.update r).reading fd false), tail)
    (.intro ?_ (.intro update (.intro _ (.intro (advanceStep (r := r) left) rfl)))))
  exact Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.exit readingTest.quoted)) (ordinary rfl done)))

theorem stdin :
    Valid (machine d cap p) ((plans d cap).next false) (fun _ => .reads c 0 0 cs tail r)
      (.input c 0 cs tail r) := by
  refine firstRoute rfl ?_
  intro w x h
  let .intro hc (.intro hi (.intro bound (.intro _ (.intro left eq)))) := h
  subst x c
  have ready := openedAt (d := d) (p := p) (cap := cap) (w := w) (cs := cs) (mid := cs) (rest := tail)
    (tail := tail) (r := r) (q := r) (fd := 0) bound left (by decide)
  have acq : Runs p acquire (w.frame.reading 0 true) cs (.continued (w.frame.reading 0 true)) cs := by
    apply Runs.branch (b := false) (more := cs)
    case he => exact .gt32 (y := Int32.ofNat w.frame.i) (.var rfl) (by rw [hi]; rfl)
    exact Runs.discard .unit
  have done : Runs p finish ((w.frame.update r).reading 0 false) tail
      (.continued ((w.frame.update r).reading 0 false)) tail := by
    apply Runs.branch (b := false) (more := tail)
    case he => apply pathTest; simp [Frame.update, hi]
    exact Runs.discard .unit
  simpa only [hi, show Int32.ofNat 0 = 0 from rfl] using ready acq done

theorem fileOk (pos : 0 < i) (valid : 0 <= fd) :
    Valid (machine d cap p) ((plans d cap).next false)
      (fun _ => .reads c (Int32.ofNat i) fd cs (closeFile fd 0 :: tail) r)
      (.input c i (openFile (Int32.ofNat i) fd :: cs) tail r) := by
  refine firstRoute rfl ?_
  intro w x h
  let .intro hc (.intro hi (.intro bound (.intro index (.intro left eq)))) := h
  subst x c i
  have hp := pos32 pos index
  apply openedAt bound left valid (openPath hp)
  apply Runs.branch (pathTest (z := w.frame.update r) (decide_eq_true hp))
  apply Runs.branch (b := false) (more := tail)
  case he => exact closeTest
  exact Runs.discard .unit

theorem closeError (pos : 0 < i) (valid : 0 <= fd) :
    Valid (machine d cap p) ((plans d cap).next true)
      (fun _ => .reads c (Int32.ofNat i) fd cs (closeFile fd (-1) :: report (Int32.ofNat i) :: tail) r)
      (.input c i (openFile (Int32.ofNat i) fd :: cs) tail r.fault) := by
  refine checkRoute (r := opened ()) (.tail _ (.head _)) ?_
  intro w x h
  let .intro hc (.intro hi (.intro bound (.intro index (.intro left eq)))) := h
  subst x c i
  have hp := pos32 pos index
  apply openedAt bound left valid (openPath hp)
  apply Runs.branch (pathTest (z := w.frame.update r) (decide_eq_true hp))
  apply Runs.branch (b := true) (more := report (Int32.ofNat w.frame.i) :: tail)
  case he => exact closeTest
  simp only [Frame.update, Result.fault, Bool.or_true]
  exact reportInput (z := w.frame.update r)

theorem missingFile (pos : 0 < i) :
    Valid (machine d cap p) ((plans d cap).next true) (fun _ => Protocol.origin)
      (.input c i (openFile (Int32.ofNat i) (-1) :: report (Int32.ofNat i) :: tail)
        tail {failed := true}) := by
  refine firstRoute rfl ?_
  intro w x h
  let .intro hc (.intro hi (.intro _ (.intro index (.intro left eq)))) := h
  subst x c i
  let r : Result := {failed := true}
  let mid := report (Int32.ofNat w.frame.i) :: tail
  have test : Calculates (.unary .i32LtZero (.var "input"))
      (w.frame.reading (-1) true) mid (.bool true) mid := .lt32 (y := -1) (.var rfl) rfl
  have fixed : Flow.Uniform.Straight missing := by
    simp [Flow.Uniform.Straight, missing, selectInput, failInput, script]
  refine .intro prep (.intro _ (.intro (setupStep (p := p) (z := w.frame) (cs := openFile
    (Int32.ofNat w.frame.i) (-1) :: mid) (tail := mid) (fd := -1) (openPath (pos32 pos index)))
    (.intro fixed (.intro (.continued ((w.frame.update r).reading (-1) true), tail)
      (.intro ?_ (.intro update (.intro _ (.intro (advanceStep (r := r) left) rfl))))))))
  apply ordinary (s := missing) rfl
  refine Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr (Step.branch test.quoted)) ?_))
  simp only [r, Frame.update, Bool.or_true, Bool.false_eq_true, ite_false]
  exact reportInput

end Gnosis.Verifier.Stream.Copy.Control
