import Verifier.WriterModule

/-! A single call site at a positive read. Invoke the actual provider
on its own locals. The caller resumes in its own environment, with
the exact remaining replies. No semantics for arbitrary calls yet. -/
namespace Gnosis.Verifier.Stream.Copy.Writer.Standalone
open Gnosis.Language

def resume (z : Frame) (fd : Int32) (status : Int32) : EvalEnv :=
  if status = 0 then z.reading fd true else z.abort.reading fd false

def Invoke (p : Program) (z : Frame) (fd : Int32) (bs : Data) (cs : Calls)
    (env : EvalEnv) (rest : Calls) : Prop :=
  exists fuel status, executeWithFuel p (values bs) {} fuel cs =
    (.returned (.i32 status), {remainingCalls := rest}) /\ env = resume z fd status

variable {p caller : Program} {z : Frame} {fd : Int32}
  {bs pending out : Data} {cs tail rest : Calls} {env : EvalEnv}
  {target impl proof : String}

theorem Returns.invoke_iff (result : Returns p bs cs tail pending) :
    Invoke p z fd bs cs env rest <->
      env = (if pending = [] then z.reading fd true else z.abort.reading fd false) /\
      rest = tail := by
  have same : resume z fd (code pending) =
      (if pending = [] then z.reading fd true else z.abort.reading fd false) := by
    cases pending <;> rfl
  rw [<- same]
  constructor
  . intro h
    let .intro f (.intro r (.intro actual eq)) := h
    let .intro value remaining := result.all _ _ _ actual
    rw [Language.Value.i32.inj value] at eq
    exact .intro eq (congrArg RuntimeState.remainingCalls remaining)
  . intro h
    let .intro m enough := result.enough
    rw [h.2]
    exact .intro m (.intro _ (.intro (enough m (Nat.le_refl _)) h.1))

/-- Compare the caller after its read and standalone call with the
entire inline read body. Quantification includes the exact call suffix
and every caller local. Any implementation meeting Export suffices. -/
theorem inline_iff {block : Stmt} (writer : Export block) (result : Returns p bs cs tail pending)
    (pos : 0 < bs.length) (le : bs.length <= z.cap) (bound : z.cap < 2^63)
    (drain : Protocol.Drains 0 bs cs tail out pending) :
    Invoke p z fd bs cs env rest <->
      Runs caller (readWith block) (z.reading fd true)
        (receive z.cap fd (Int64.ofNat bs.length) :: cs) (.continued env) rest := by
  rw [result.invoke_iff]
  have path := Writer.read (writer.implements caller) (z := z) (fd := fd) pos le bound drain
  constructor
  . intro h
    rw [h.1, h.2]
    exact path
  . intro actual
    have same := actual.unique path
    exact .intro (EvalResult.continued.inj same.1) same.2

theorem Checked.inline (c : Checked target impl proof)
    (pos : 0 < bs.length) (le : bs.length <= z.cap) (bound : z.cap < 2^63)
    (drain : Protocol.Drains 0 bs cs tail out pending) :
    Invoke c.source z fd bs cs env rest <->
      Runs caller (readWith c.cert.block) (z.reading fd true)
        (receive z.cap fd (Int64.ofNat bs.length) :: cs) (.continued env) rest :=
  inline_iff (certified c.valid) (c.returns drain (by omega)) pos le bound drain

end Gnosis.Verifier.Stream.Copy.Writer.Standalone
