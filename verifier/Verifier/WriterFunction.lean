import Verifier.WriterContract

/-! A writer with its own stack frame. The only arguments are the
buffer handle and the valid byte count. It reports an output error
itself and returns an i32 status. The caller must act on that status. -/
namespace Gnosis.Verifier.Stream.Copy.Writer.Standalone
open Gnosis.Language
open WriteCertificate (name afterName)
open WriteCertificate.Proof (slots)

def parameters : List (Prod String Ty) := [("buffer", .i64), ("n", .i64)]

def args (n : Int64) : EvalEnv := .mk [("buffer", .i64 1), ("n", .i64 n)]
def locals (n : Int64) (code : Int32) : EvalEnv := (args n).bind "status" (.i32 code)
def frame (n : Int64) (off : Nat) (len : Int64) (code : Int32 := 0) :=
  slots (locals n code) off len

def pass (a : WriteCertificate.Proof) : Stmt :=
  .bind "k" (.stream .write [.i32Lit 1, .var "buffer", a.start.expr name, a.length.expr name])
    (.ite (.unary .i64SgtZero (.var "k")) a.update
      (.seq (.discard (.stream .report [.i32Lit 0]))
        (.seq (.assign "status" (.i32Lit 1)) (.assign "pending" (a.stop.expr afterName)))))

def body (a : WriteCertificate.Proof) : Stmt :=
  .local "status" .i32 (.i32Lit 0)
    (.local "offset" .i64 (.i64Lit 0)
      (.local "pending" .i64 (.var "n")
        (.seq (loop writeCond (pass a)) (.return (.var "status")))))

def code (pending : Data) : Int32 := if pending = [] then 0 else 1

variable {p : Program} {a : WriteCertificate.Proof} {n : Int64} {off : Nat} {cs tail : Calls} {bs out pending : Data}

theorem supported (a : WriteCertificate.Proof) : Fragment true (body a) := by
  cases h : a.advance <;> simp [body, loop, writeCond, pass, WriteCertificate.Proof.update,
    h, Fragment, StreamOnly, StreamArgs, Arithmetic.Term.pureExpr]

private theorem test {len : Int64} {b : Bool} {result : Int32} (h : decide (0 < len) = b) :
    Calculates writeCond (frame n off len result) cs (.bool b) cs :=
  .gt64 (y := len) (.var rfl) h

private theorem advance (ok : a.Valid) {k : Nat}
    (pos : 0 < k) (le : k <= bs.length) (bound : off + bs.length < 2^63)
    (inv : a.invariant n off bs.length) :
    Runs p (pass a) (frame n (a.cursor off) (Int64.ofNat bs.length))
      (send off bs.length (Int64.ofNat k) :: cs)
      (.continued (frame n (a.cursor (off+k)) (Int64.ofNat (bs.drop k).length))) cs := by
  rw [List.length_drop, Int64.ofNat_sub _ _ le]
  apply Runs.bind "k" (v := .i64 (Int64.ofNat k)) (more := cs)
    (r := .continued ((frame n (a.cursor (off+k))
      (Int64.ofNat bs.length - Int64.ofNat k)).bind "k" (.i64 (Int64.ofNat k))))
    (WriteCertificate.Proof.submit (env := locals n 0) ok rfl rfl inv)
  apply Runs.branch (b := true) (more := cs)
  . exact .gt64 (y := Int64.ofNat k) (.var rfl) (decide_eq_true (positive pos (by omega)))
  exact WriteCertificate.Proof.success (env := locals n 0) ok rfl inv k

private theorem blocked (ok : a.Valid) {r : Int64} (bad : r <= 0) (inv : a.invariant n off bs.length) :
    Runs p (pass a) (frame n (a.cursor off) (Int64.ofNat bs.length))
      (send off bs.length r :: report 0 :: cs)
      (.continued (frame n (a.cursor off) 0 1)) cs := by
  apply Runs.bind "k" (v := .i64 r) (more := report 0 :: cs)
    (r := .continued ((frame n (a.cursor off) 0 1).bind "k" (.i64 r)))
    (WriteCertificate.Proof.submit (env := locals n 0) ok rfl rfl inv)
  apply Runs.branch (b := false) (more := report 0 :: cs)
  . exact .gt64 (y := r) (.var rfl) (decide_eq_false (by
      rw [Int64.le_iff_toInt_le] at bad; rw [Int64.lt_iff_toInt_lt]; omega))
  have stop := a.stop.calculates (cs := cs) (WriteCertificate.Proof.readAfter (env := locals n 1) (k := r) ok rfl inv)
  rw [ok.stop, Arithmetic.Form.literal] at stop
  refine Runs.seq (Runs.discard (v := .unit) (rest := cs) (.call (.cons .i32 .nil) rfl)) ?_
  exact Runs.seq (Runs.assign (v := .i32 1) (rest := cs) .i32 rfl) (Runs.assign stop rfl)

private theorem iterates (ok : a.Valid) (h : Protocol.Drains off bs cs tail out pending)
    (bound : off + bs.length < 2^63) (inv : a.invariant n off bs.length) :
    exists cursor, Iterates p writeCond (pass a) (frame n (a.cursor off) (Int64.ofNat bs.length))
      cs (frame n cursor 0 (code pending)) tail := by
  induction h using Protocol.drainInduction with
  | done off tail => exact .intro (a.cursor off) (Iterates.done (test rfl))
  | @stop off bs tail r pos bad =>
    rw [code, ite_eq_right (show Not (bs = []) by intro e; simp [e] at pos)]
    exact .intro (a.cursor off) (Iterates.step (test (decide_eq_true (positive pos (by omega))))
      (blocked ok bad inv) (Iterates.done (test rfl)))
  | @step off k bs cs tail out pending pos le _ ih =>
    have next : a.invariant n (off+k) (bs.drop k).length := by
      rw [WriteCertificate.Proof.balance ok, List.length_drop, show off+k+(bs.length-k) = off+bs.length by omega]
      exact (WriteCertificate.Proof.balance ok).mp inv
    let .intro cursor rest := ih (by rw [List.length_drop]; omega) next
    exact .intro cursor (Iterates.step (test (decide_eq_true (positive (by omega) (by omega))))
      (advance ok pos le bound inv) rest)

theorem run (ok : a.Valid) (h : Protocol.Drains 0 bs cs tail out pending) (bound : bs.length < 2^63) :
    Runs p (body a) (args (Int64.ofNat bs.length)) cs (.returned (.i32 (code pending))) tail := by
  let n := Int64.ofNat bs.length
  let .intro cursor it := iterates (p := p) (n := n) ok h (by omega)
    ((WriteCertificate.Proof.balance ok).mpr (by simp [n]))
  rw [show a.cursor 0 = 0 by simp [WriteCertificate.Proof.cursor]] at it
  apply Runs.slot "status" (v := .i32 0) (more := cs) (r := .returned (.i32 (code pending))) .i32 rfl
  apply Runs.slot "offset" (v := .i64 0) (more := cs) (r := .returned (.i32 (code pending))) .i64 rfl
  apply Runs.slot "pending" (v := .i64 n) (more := cs) (r := .returned (.i32 (code pending))) (.var rfl) rfl
  exact Runs.seq it.runs (Runs.ret (code := code pending) (.var rfl))

end Gnosis.Verifier.Stream.Copy.Writer.Standalone
