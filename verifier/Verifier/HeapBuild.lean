import Compiler.HeapSafety
import Verifier.Effects

/-! Per-case translation validation. The submitted R proof is checked
with the *same* effect history on both sides of the translation. -/
namespace Gnosis.Verifier.MemoryWorkflow.Build
open Gnosis.Language Gnosis.Language.Tokens Gnosis.Libraries.Memory
open Gnosis.Prover.Reasoning Gnosis.Compiler
open Gnosis.Verifier.Stream

variable {impl spec binding proof : String}

structure Input (impl spec binding proof : String) where
  source : Program
  name : String
  parameter : String
  body : Stmt
  contract : Contract
  outline : Ground.Outline
  parsed : ML.parseProgram impl = .ok source
  typed : checkProgram source = .ok ()
  entry : lookupFunction source name = some (.mk name [(parameter,.i64)] .i64 body)
  reviewed : parseSpec spec = .ok contract
  linked : parseBinding contract binding = .ok (qualify source.moduleName name)
  submitted : parseProof contract proof = .ok outline
  positive : contract.theory.positiveClaim = true

/-- Preserve both source acceptance policies, including the narrower
straight-line grammar for cases without brackets. -/
def load (impl spec binding proof : String) : Except String (Input impl spec binding proof) := do
  match h : parseSpec spec with
  | .error msg => throw msg
  | .ok c =>
    if c.theory.atoms.any (fun a => a.2.calls.isSome) then
      let v <- Mixed.verify impl spec binding proof c h
      return .mk v.source v.name v.parameter v.body v.contract v.outline v.parsed v.typed
        v.entry v.reviewed v.linked v.submitted v.positive
    let v <- MemoryWorkflow.verify impl spec binding proof
    let p := v.source.program
    match found : lookupFunction p p.entry with
    | some (.mk name [(x,.i64)] .i64 body) =>
      if same : name = p.entry then
        return .mk p p.entry x body v.contract v.outline v.source.parsed v.source.typed
          (by rw [same] at found; exact found) v.reviewed
          (v.linked.trans (congrArg Except.ok v.source.named)) v.submitted v.positive
      throw "wrong memory entry"
    | _ => throw "missing memory entry"

def Holds (v : Input impl spec binding proof) (m : Machine.IR.Module) (c : Case) :=
  let cs := c.calls.getD []
  Mixed.Holds v.source v.body v.parameter v.contract.limit {c with calls := some cs} /\
  Schedule.Restored cs /\
  exists es heap,
    Effects.Returns v.source v.contract.limit (Mixed.start v.body v.parameter c) es c.expected heap /\
    HeapIR.Executes m v.contract.limit c.input cs es heap c.expected /\
    forall id, lookup heap id = none

/-- Compare arbitrary completed runs at a proved case. No fuel bound
appears in the conclusion and the target cannot choose its own replies. -/
theorem Holds.agreement {v : Input impl spec binding proof} {m c es h y n tape log last w}
    (ok : Holds v m c)
    (source : Effects.Returns v.source v.contract.limit (Mixed.start v.body v.parameter c) es y h)
    (ir : HeapIR.Runs m v.contract.limit c.input (c.calls.getD []) n tape log last w) :
    log = es /\ w = .w64 y.toBitVec /\ last.heap = h /\
    last.pending = [] /\ last.phase = .closed /\ last.blobs = #[] /\
    forall id, lookup h id = none := by
  let .intro _ (.intro _ (.intro _ (.intro _ (.intro run (.intro ex clean))))) := ok
  let .intro events (.intro result heap) := Effects.unique source run
  let .intro logs (.intro val (.intro closed (.intro done (.intro final freed)))) := ex.all ir
  rw [events,result,heap]
  exact .intro logs (.intro val (.intro final (.intro done (.intro closed (.intro freed clean)))))

def checkCase (v : Input impl spec binding proof) (m : Machine.IR.Module) :
    Ground.Oracle (Holds v m) := fun c => do
  let cs := c.calls.getD []
  let .up legal <- Schedule.checkRestored 0 cs
  let start := Mixed.start v.body v.parameter c
  let out <- Effects.run v.source v.contract.limit Limits.depth start
  if right : out.value = c.expected then
    if clean : out.heap.all Option.isNone then
      let .up ir <- HeapIR.validate m Limits.depth v.contract.limit c.input cs out.events out.heap c.expected
      have run : Effects.Returns v.source v.contract.limit start out.events c.expected out.heap := by
        rw [<- right]; exact out.derivation
      return .up (.intro (Mixed.sound rfl legal.1 run clean) (.intro legal.2
        (.intro out.events (.intro out.heap (.intro run (.intro ir (Memory.Source.cleanup clean)))))))
    throw "live allocation at return"
  throw "unexpected result in memory replay"

structure Artifact (impl spec binding proof text : String) where
  input : Input impl spec binding proof
  module : Machine.IR.Module
  generated : HeapIR.compile input.source input.name input.contract.limit = .ok text
  decoded : HeapIR.decode text = some module
  certificate : Ground.Certified input.contract.theory (Holds input module) input.outline

variable {text : String}

/-- Every claim is interpreted over both machines. At least one declared
case completes, even when the other claims contain implications. -/
theorem Artifact.guarantee (a : Artifact impl spec binding proof text) :
    let v := a.input
    ML.parseProgram impl = .ok v.source /\ checkProgram v.source = .ok () /\
    lookupFunction v.source v.name = some (.mk v.name [(v.parameter,.i64)] .i64 v.body) /\
    Linking.Resolved v.source v.body /\ parseSpec spec = .ok v.contract /\
    parseBinding v.contract binding = .ok (qualify v.source.moduleName v.name) /\
    parseProof v.contract proof = .ok v.outline /\
    HeapIR.compile v.source v.name v.contract.limit = .ok text /\
    HeapIR.decode text = some a.module /\
    Ground.Supported (v.contract.theory.meaning (Holds v a.module)) v.contract.theory.claims /\
    exists e, List.Mem e v.contract.theory.atoms /\ Holds v a.module e.2 := by
  let v := a.input
  exact .intro v.parsed (.intro v.typed (.intro v.entry (.intro (Linking.resolved v.typed v.entry)
    (.intro v.reviewed (.intro v.linked (.intro v.submitted (.intro a.generated
    (.intro a.decoded (.intro a.certificate.sound (a.certificate.witness v.positive))))))))))

def validate (v : Input impl spec binding proof) (text : String)
    (generated : HeapIR.compile v.source v.name v.contract.limit = .ok text) :
    Except String (Artifact impl spec binding proof text) := do
  match decoded : HeapIR.decode text with
  | none => throw "unsupported heap IR or service"
  | some m =>
    let cert <- Ground.check v.contract.theory (checkCase v m) v.outline
    return .mk v m generated decoded cert

def build (impl spec binding proof : String) (file : Option String := none) :
    Except String (Sigma (fun text => Artifact impl spec binding proof text)) := do
  let v <- load impl spec binding proof
  match generated : HeapIR.compile v.source v.name v.contract.limit with
  | .error msg => throw msg
  | .ok text =>
    if let some supplied := file then
      if same : supplied = text then
        return .mk supplied (<- validate v supplied (by rw [same]; exact generated))
      throw "heap IR differs from generated file"
    return .mk text (<- validate v text generated)

end Gnosis.Verifier.MemoryWorkflow.Build
