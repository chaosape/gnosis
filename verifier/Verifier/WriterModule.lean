import Verifier.WriterFunction
import Verifier.WriterExports

/-! Source-level checker for one writer against the fixed borrowing
contract. The original interface names the function directly.
The module interface also checks a named contract and the remaining
proof obligations in WriterInterface. -/
namespace Gnosis.Verifier.Stream.Copy.Writer.Standalone
open Gnosis.Language
open Gnosis.Libraries.Memory

structure Checked (target impl proof : String) (contract : String := target)
    (extra : List Discharge := []) where
  source : Program
  stmt : Stmt
  cert : WriteCertificate.Proof
  peel : Bool
  parsed : Source.parseProgram impl = .ok source
  typed : checkProgram source = .ok ()
  named : Tokens.qualify source.moduleName source.entry = target
  single : source.functions = [.mk source.entry parameters .i32 stmt]
  entry : lookupFunction source source.entry = some (.mk source.entry parameters .i32 stmt)
  evidence : parseProof proof = .ok (.mk contract [] (.mk "execution" (.writeLoop cert peel) :: extra))
  valid : cert.Valid
  same : SameControl (body cert) (Peeling.target peel stmt)

def checkEvidence {proof contract : String} {extra : List Discharge}
    (target impl : String) (a : WriteCertificate.Proof) (peel : Bool)
    (ev : parseProof proof = .ok (.mk contract [] (.mk "execution" (.writeLoop a peel) :: extra))) :
    Except String (Checked target impl proof contract extra) := do
  let .mk p parsed <- Interface.parse "impl" (Source.parseProgram impl)
  let .mk _ typed <- Interface.parse "impl" (checkProgram p)
  let some fn := lookupFunction p p.entry | throw "writer entry missing"
  if sig : Tokens.qualify p.moduleName p.entry = target /\
      p.functions = [.mk p.entry parameters .i32 fn.body] /\
      lookupFunction p p.entry = some (.mk p.entry parameters .i32 fn.body) then
    let .up ok <- a.check
    if same : SameControl (body a) (Peeling.target peel fn.body) then
      return .mk p fn.body a peel parsed typed sig.1 sig.2.1 sig.2.2 ev ok same
    else throw "writer control differs from the submitted evidence"
  else throw "expected one named writer of type i64 -> i64 -> i32"

def check (target impl proof : String) : Except String (Checked target impl proof) := do
  match ev : parseProof proof with
  | .error msg => throw s!"proof: {msg}"
  | .ok (.mk key [] [.mk "execution" (.writeLoop a peel)]) =>
    if eq : key = target then
      checkEvidence target impl a peel (by rw [<- eq]; exact ev)
    else throw "writer proof name disagrees with the target"
  | _ => throw "expected exactly one writeLoop proof of execution"

def values (bs : Data) : List Language.Value := [.i64 1, .i64 (Int64.ofNat bs.length)]

structure Returns (p : Program) (bs : Data) (cs tail : Calls) (pending : Data) : Prop where
  enough : exists bound, forall fuel, bound <= fuel ->
    executeWithFuel p (values bs) {} fuel cs =
      (.returned (.i32 (code pending)), {remainingCalls := tail})
  all : forall fuel v s, executeWithFuel p (values bs) {} fuel cs = (.returned v, s) ->
    v = .i32 (code pending) /\ s = {remainingCalls := tail}

variable {target impl proof contract : String} {extra : List Discharge} {bs out pending : Data} {cs tail : Calls} {cap : Nat}

theorem Checked.returns (c : Checked target impl proof contract extra)
    (drain : Protocol.Drains 0 bs cs tail out pending) (bound : bs.length < 2^63) :
    Returns c.source bs cs tail pending := by
  have path := transfer (run (p := c.source) c.valid drain bound) c.same
  have scope := Peeling.supported ((supported c.cert).transport c.same)
  have app := application_iff (cs := cs) (vs := values bs) c.entry rfl
  constructor
  . let .intro m ok := path.sound
    exact .intro m (fun f big => (app f _ _).mpr (ok f big))
  . intro f v s h
    have actual := Fragment.complete scope ((app f v s).mp h)
    have eq := actual.1.unique path
    refine .intro (EvalResult.returned.inj eq.1) ?_
    have frame := actual.2.2.frame
    rw [show s.remainingCalls = tail from eq.2] at frame
    exact frame

/-- One schedule and one borrowed slice for the interpreter and SL. -/
theorem Checked.guarantee (c : Checked target impl proof contract extra) {h : Heap}
    (le : bs.length <= cap) (bound : cap < 2^63) (hit : Gnosis.Libraries.Memory.read h base bs.length = some bs)
    (drain : Protocol.Drains 0 bs cs tail out pending) :
    Source.parseProgram impl = .ok c.source /\ checkProgram c.source = .ok () /\
    Tokens.qualify c.source.moduleName c.source.entry = target /\
    c.source.functions = [.mk c.source.entry parameters .i32 c.stmt] /\
    Returns c.source bs cs tail pending /\ out ++ pending = bs /\ Writes cs tail pending /\
    forall a b, Path cap Authorized cs h a b tail h a (b ++ out) := by
  let .intro balance events := accounting drain
  exact .intro c.parsed (.intro c.typed (.intro c.named (.intro c.single
    (.intro (c.returns drain (by omega)) (.intro balance (.intro events
      (drain.path authorize (by omega) hit)))))))

end Gnosis.Verifier.Stream.Copy.Writer.Standalone
