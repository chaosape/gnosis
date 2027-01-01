import Verifier.EntryWitness
import Verifier.ProtocolProof
import Verifier.StreamBinding
import Verifier.StreamInterface
import Language.ML
import Compiler.Render

/-! Application-independent source interface for the execution model.
The specification chooses the domain and the conclusions. Bind every
claim to the same program entry. Only established families become R
premises. The client supplies all logical derivations. -/
namespace Gnosis.Verifier.Stream.Executions
open Gnosis.Language Gnosis.Language.Tokens Gnosis.Prover.Reasoning

structure Contract where
  ns : String
  theory : EntryCase.Theory
  helpers : List Helpers.Contract
  loops : Option ProtocolLoop.Contract

def recognizes (text : String) : Bool :=
  match splitHeader text with
  | .ok (h, "executions" :: _) => h.imports.isEmpty
  | _ => false

private def ownNamespace : Parser String := do
  expect "namespace"
  return <- qualified

def parseSpec := parseAll (do
  let ns <- ownNamespace
  let t <- EntryCase.statements
  if t.claims.isEmpty then throw "expected an executions block"
  let helpers <- Helpers.parse
  let loops <- ProtocolLoop.parse helpers
  let goals := (t.claims ++ (loops.map Ground.Theory.claims).getD []).map Prod.fst
  if !decide (goals ++ helpers.map Helpers.Contract.name).Nodup then throw "duplicate entry claim"
  let specs := (loops.map Ground.Theory.atoms).getD []
  let uses := specs.flatMap fun r => r.2.uses.flatMap fun row => row.2.steps
  let checked <- helpers.mapM fun h => do
    let inputs := ((uses.filter h.used).map Helpers.Use.actuals).eraseDups
    if inputs.isEmpty then throw s!"unused helper {h.name}"
    return {h with instances := inputs}
  return Contract.mk ns t checked loops)

def parseBind (c : Contract) (text : String) : Except String (List Binding) := do
  let bs <- parseWithSignatures (fun key => c.helpers.any (fun d =>
    qualify c.ns d.name == key && d.args.isBinary)) text
  let names := (c.theory.claims ++ (c.loops.map Ground.Theory.claims).getD []).map (fun e => qualify c.ns e.1)
  let helpers := c.helpers.map (fun d => qualify c.ns d.name)
  if !decide ((bs.map Binding.contract).Perm (names ++ helpers)) ||
      !bs.all (fun b => b.moduleName == c.ns && (names.contains b.contract == (b.entry == "gnosis_main"))) then
    throw "bind every execution claim once to the declared gnosis_main and each helper to its function"
  return bs

def parseProof (c : Contract) := parseAll (do
  if (<- ownNamespace) != c.ns then throw "execution proof namespace differs"
  return (<- EntryCase.proofSection (c.theory.atoms.map Prod.fst),
    <- EntryCase.proofSection (c.helpers.map Helpers.Contract.name) "helpers",
    <- ProtocolLoop.parseProof c.loops))

structure Verified (impl spec mapping proof : String) where
  source : Program
  contract : Contract
  bindings : List Binding
  outline : Ground.Outline
  helperProof : Ground.Outline
  helpers : Helpers.Certified source bindings contract.helpers helperProof
  inductionProof : Option ProtocolLoop.Outline
  loops : ProtocolLoop.Certified source contract.loops inductionProof
  parsed : ML.parseProgram impl = .ok source
  audited : parseSpec spec = .ok contract
  bound : parseBind contract mapping = .ok bindings
  submitted : parseProof contract proof = .ok (outline,helperProof,inductionProof)
  named : source.moduleName = contract.ns /\ source.entry = "gnosis_main"
  typed : checkProgram source = .ok ()
  entry : exists name body, lookupFunction source source.entry =
    some (.mk source.entry [(name,.i32)] .i32 body)
  required : contract.theory.positiveClaim = true
  evidence : Ground.Certified contract.theory (EntryCase.Family.Holds source) outline
  registry : Ground.Supported (contract.theory.meaning fun f =>
    EntryCase.Family.Holds source f /\ EntryCase.recovered f) evidence.ctx

def verify (impl spec mapping proof : String) (lib : Library := [])
    (depth : Nat := Limits.depth) :
    Except String (Verified impl spec mapping proof) := do
  let .mk c audit <- Copy.Interface.parse "spec" (parseSpec spec)
  let .mk bs bound <- Copy.Interface.parse "bind" (parseBind c mapping)
  let .mk (o,ho,inductionProof) submitted <- Copy.Interface.parse "proof" (parseProof c proof)
  let .mk p source <- Copy.Interface.parse "impl" (ML.parseProgram impl)
  let .mk () typed <- Copy.Interface.parse "types" (checkProgram p)
  if named : p.moduleName = c.ns /\ p.entry = "gnosis_main" then
    if pos : c.theory.positiveClaim then
      let helpers <- Ground.check (Helpers.theory c.helpers) (Helpers.verify p bs) ho lib
      let loops <- ProtocolLoop.certify typed lib (Helpers.rules helpers) c.loops inductionProof
      let .mk checked registry <- Ground.checkPair c.theory (EntryCase.validate typed depth) o lib
      match found : lookupFunction p p.entry with
      | some (.mk fn [(arg,.i32)] .i32 body) =>
        if same : fn = p.entry then
          return .mk p c bs o ho helpers inductionProof loops source audit bound submitted named typed
            (.intro arg (.intro body (by rw [same] at found; exact found))) pos checked registry
        throw "entry name differs from selected function"
      | _ => throw "expected gnosis_main : i32 -> i32"
  throw "expected the bound entry and a positive execution claim"

variable {impl spec mapping proof : String} (v : Verified impl spec mapping proof)

def Verified.emit := Compiler.Machine.checked v.source

theorem Verified.helperContracts :
    Symbolic.Every v.contract.helpers (Helpers.Holds v.source v.bindings) :=
  Helpers.exported v.helpers

theorem Verified.conclusions :
    Ground.Supported (v.contract.theory.meaning (EntryCase.Family.Holds v.source))
      v.contract.theory.claims :=
  v.evidence.sound

theorem Verified.realized :
    exists e, List.Mem e v.contract.theory.atoms /\
      exists input, List.Mem input e.2.inputs /\ EntryCase.Realized v.source (e.2.atInput input.sample) := by
  let .intro e (.intro mem success) := v.evidence.witness v.required
  have live := e.2.nonempty
  cases eq : e.2.inputs with
  | nil => simp [eq] at live
  | cons x xs =>
    have hit : List.Mem x e.2.inputs := by rw [eq]; exact .head _
    exact .intro e (.intro mem (.intro x (.intro hit (success x hit x.sample x.matches_sample).1)))

theorem Verified.emitted {ir : String} (out : v.emit = .ok ir) :
    Compiler.compileProgram v.source = .ok ir /\
    Compiler.Machine.render (Compiler.Machine.lower v.source) = .ok ir /\
    Ground.Supported (v.contract.theory.meaning (EntryCase.Family.Holds v.source))
      v.contract.theory.claims :=
  let ok := Compiler.Machine.checked_ok out
  .intro ok.1 (.intro ok.2 v.conclusions)

theorem Verified.loopClaims {ir : String} (out : v.emit = .ok ir) {plan : ProtocolLoop.Contract}
    (declared : v.contract.loops = some plan) :
    Compiler.compileProgram v.source = .ok ir /\
    Compiler.Machine.render (Compiler.Machine.lower v.source) = .ok ir /\
    Ground.Supported (plan.meaning (ProtocolLoop.Holds v.source)) plan.claims := by
  have ok := Compiler.Machine.checked_ok out
  have h := v.loops
  rw [declared] at h
  generalize v.inductionProof = o at h
  cases h with
  | proved _ _ _ cert => exact .intro ok.1 (.intro ok.2 cert.sound)

end Gnosis.Verifier.Stream.Executions
