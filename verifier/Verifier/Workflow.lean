import Verifier.Execution
import Verifier.Contract
import Language.Source

/-! Four-file workflow for the first executable fragment.

The implementation is elaborated to a typed `Program`.  The independent
binding and audit markers are checked against that program.  Execution cases
in the proof file are replayed by the executable evidence checker.  These
checks cover the listed executions; they are not a universal theorem over all
draw values, write partitions or environment behaviors. -/

namespace Gnosis.Verifier

open Gnosis.Language
open Gnosis.Language.Source

structure AuditedSpec where
  name : String
  entry : String
  behavior : Contract.Behavior
  deriving Repr

structure AuditedBinding where
  name : String
  entry : String
  params : List (Prod String Ty)
  result : Ty
  behavior : Contract.Behavior
  deriving Repr

structure ProofCase where
  name : String
  count : UInt32
  draws : List Int32
  expectedExit : Int32
  expectedStdout : List UInt8
  deriving Repr

structure CheckedExecution where
  name : String
  claim : ExecutionClaim
  evidence : TraceEvidence
  verified : VerifiedExecution claim evidence
  behavior : Contract.Behavior
  count : UInt32
  contract : Contract.Expected
  contractDefinition :
    contract = Contract.expected behavior count claim.script
  proofExit : Int32
  proofStdout : List UInt8
  proofMatchesContract :
    proofExit = contract.exit /\
      proofStdout = contract.stdout

structure WorkflowResult where
  program : Program
  typed : checkProgram program = .ok ()
  executions : List CheckedExecution

private def parseNat (text : String) : Except String Nat :=
  match text.toNat? with
  | some value => pure value
  | none => .error s!"invalid natural number {text}"

private def parseU32 (text : String) : Except String UInt32 := do
  let value <- parseNat text
  if value > 4294967295 then .error s!"u32 out of range: {text}" else pure (UInt32.ofNat value)

private def parseI32 (text : String) : Except String Int32 := do
  let value <- match text.toInt? with
    | some value => pure value
    | none => .error s!"invalid signed integer {text}"
  if value < -2147483648 || value > 2147483647 then
    .error s!"i32 out of range: {text}"
  else
    pure (Int32.ofInt value)

private def parseByte (text : String) : Except String UInt8 := do
  let value <- parseNat text
  if value > 255 then .error s!"byte out of range: {text}" else pure (UInt8.ofNat value)

private def parseSpec (source : SExpr) : Except String AuditedSpec := do
  match source with
  | .list (.atom "spec" :: .atom name :: .list [.atom "entry", .atom entry] :: rest) =>
      let hasInitial := rest.any (fun item => match item with
        | .list [.atom "initial", .atom "heap-empty", .atom "rng-closed"] => true
        | _ => false)
      let hasSuccess := rest.any (fun item => match item with
        | .list [.atom "success", .atom "exit-0", .atom "heap-empty",
            .atom "rng-closed"] => true
        | _ => false)
      let hasOutput := rest.any (fun item => match item with
        | .list [.atom "stdout", .atom "signed-decimal-lf"] => true
        | _ => false)
      let hasFailure := rest.any (fun item => match item with
        | .list [.atom "failure", .atom "exit-1", .atom "heap-empty",
            .atom "rng-closed"] => true
        | _ => false)
      let hasPrefix := rest.any (fun item => match item with
        | .list [.atom "write-error", .atom "preserves-accepted-prefix"] => true
        | _ => false)
      let behaviorName := rest.findSome? (fun item => match item with
        | .list [.atom "behavior", .atom behavior] => some behavior
        | _ => none)
      match behaviorName with
      | none => .error "specification does not name a behavioral contract"
      | some behaviorName =>
          match Contract.Behavior.parse? behaviorName with
          | none => .error s!"unknown behavioral contract {behaviorName}"
          | some behavior =>
              if hasInitial && hasSuccess && hasOutput && hasFailure && hasPrefix then
                pure { name := name, entry := entry, behavior := behavior }
              else
                .error "specification omits a required launch outcome clause"
  | _ => .error "malformed specification"

private def parseParam (source : SExpr) : Except String (Prod String Ty) :=
  match source with
  | .list [.atom name, .atom ty] => do
      let ty <- Source.parseTy ty
      pure (name, ty)
  | _ => .error "binding parameter must be (name type)"

private def parseBinding (source : SExpr) : Except String AuditedBinding :=
  match source with
  | .list [.atom "bind", .atom name, .list [.atom "entry", .atom entry],
      .list [.atom "signature", .list params, .atom result],
      .list [.atom "claim", .atom claim]] => do
      let params <- params.mapM parseParam
      let result <- Source.parseTy result
      let behavior <- match Contract.Behavior.parse? claim with
        | some behavior => pure behavior
        | none => .error s!"unknown binding contract {claim}"
      pure { name := name, entry := entry, params := params, result := result
             behavior := behavior }
  | _ => .error "malformed binding"

private def parseCase (source : SExpr) : Except String ProofCase := do
  match source with
  | .list [.atom "case", .atom name,
      .list [.atom "count", .atom countText],
      .list (.atom "draws" :: drawItems),
      .list [.atom "exit", .atom exitText],
      .list (.atom "stdout" :: byteItems)] => do
      let draws <- drawItems.mapM (fun item => match item with
        | .atom text => parseI32 text
        | .list _ => .error "draw must be an integer atom")
      let bytes <- byteItems.mapM (fun item => match item with
        | .atom text => parseByte text
        | .list _ => .error "stdout byte must be an integer atom")
      pure { name := name
             count := <- parseU32 countText
             draws := draws
             expectedExit := <- parseI32 exitText
             expectedStdout := bytes }
  | _ => .error "malformed proof execution case"

private def parseProofCases (source : SExpr) : Except String (List ProofCase) :=
  match source with
  | .list (.atom "proof" :: .atom _ :: cases) => cases.mapM parseCase
  | _ => .error "malformed proof file"

private def scriptFor (proofCase : ProofCase) : Except String Script :=
  let base : Script := { drawReplies := proofCase.draws.map DrawReply.ok }
  match proofCase.name with
  | "normal" | "normal-zero" | "normal-one" | "high" | "low" => pure base
  | "open-error" => pure { base with openResult := -1 }
  | "alloc-first" => pure { base with allocationFailures := [0] }
  | "alloc-second" => pure { base with allocationFailures := [1] }
  | "draw-first" => pure { base with drawReplies := [.failure] }
  | "draw-second" => pure { base with drawReplies := [.ok 7, .failure] }
  | "draw-last" => pure { base with drawReplies := [.ok 7, .ok 2, .failure] }
  | "close-error" => pure { base with closeResult := -1 }
  | "short" => pure { base with writeReplies := [.accept 1] }
  | "prefix-error" => pure { base with writeReplies := [.accept 1, .failure] }
  | "write-error" => pure { base with writeReplies := [.failure] }
  | "zero-write" => pure { base with writeReplies := [.zero] }
  | name => .error s!"unknown proof execution case {name}"

private def checkCase (behavior : Contract.Behavior) (program : Program)
    (proofCase : ProofCase) :
    Except String CheckedExecution := do
  let script <- scriptFor proofCase
  let entryArgs : List Value := [.u32 proofCase.count]
  let run := runWithFuel program entryArgs script defaultFuel
  let expected := Contract.expected behavior proofCase.count script
  let claim : ExecutionClaim := {
    program := program
    entryArgs := entryArgs
    script := script
    expectedExit := expected.exit
    expectedStdout := expected.stdout }
  if exitMatches : proofCase.expectedExit = expected.exit then
    if stdoutMatches : proofCase.expectedStdout = expected.stdout then
      match checkEvidence claim { trace := run.trace } with
      | some verified =>
          pure { name := proofCase.name, claim := claim,
                 evidence := { trace := run.trace }, verified := verified,
                 behavior := behavior, count := proofCase.count,
                 contract := expected, contractDefinition := rfl,
                 proofExit := proofCase.expectedExit,
                 proofStdout := proofCase.expectedStdout,
                 proofMatchesContract := And.intro exitMatches stdoutMatches }
      | none => .error s!"execution proof case {proofCase.name} was rejected"
    else
      .error s!"proof case {proofCase.name} stdout disagrees with the audited contract"
  else
    .error s!"proof case {proofCase.name} exit disagrees with the audited contract"

private def requiredCases : List String :=
  ["normal", "normal-zero", "open-error", "alloc-first", "alloc-second",
   "draw-first", "draw-second", "draw-last", "close-error", "short",
   "prefix-error", "write-error", "zero-write"]

private def checkCaseCoverage (cases : List ProofCase) : Except String Unit := do
  let names := cases.map ProofCase.name
  if !names.Nodup then
    .error "proof contains duplicate execution case names"
  let missing := requiredCases.filter (fun name => !names.contains name)
  if !missing.isEmpty then
    .error s!"proof omits required execution cases: {String.intercalate ", " missing}"

private def verifyTypedSources (program : Program)
    (typeChecked : checkProgram program = .ok ())
    (specification binding proof : String) :
    Except String WorkflowResult := do
  let specSource <- Source.parseSExpr specification
  let spec <- parseSpec specSource
  let bindingSource <- Source.parseSExpr binding
  let bound <- parseBinding bindingSource
  let proofSource <- Source.parseSExpr proof
  let cases <- parseProofCases proofSource
  checkCaseCoverage cases
  if spec.name != bound.name then
    .error "specification and binding names disagree"
  if spec.entry != program.entry then
    .error "specification entry does not match the implementation"
  if bound.entry != program.entry then
    .error "binding entry does not match the implementation"
  if spec.behavior != bound.behavior then
    .error "specification behavior and binding claim disagree"
  match lookupFunction program program.entry with
  | none => .error "bound entry function is missing"
  | some fn =>
      if fn.params != bound.params || fn.result != bound.result then
        .error "binding signature does not match the typed implementation"
      else
        let mut checkedCases : List CheckedExecution := []
        for proofCase in cases do
          let checked <- checkCase spec.behavior program proofCase
          checkedCases := checkedCases ++ [checked]
        pure { program := program, typed := typeChecked, executions := checkedCases }

def verifySources (implementation specification binding proof : String) :
    Except String WorkflowResult := do
  let program <- Source.parseProgram implementation
  match h : checkProgram program with
  | .error message => .error message
  | .ok () => verifyTypedSources program h specification binding proof

theorem WorkflowResult.program_typechecked (result : WorkflowResult) :
    checkProgram result.program = .ok () :=
  result.typed

theorem CheckedExecution.program_typechecked (checked : CheckedExecution) :
    checkProgram checked.claim.program = .ok () :=
  checked.verified.typed

theorem CheckedExecution.hasApiTrace (checked : CheckedExecution) :
    ApiTrace ApiState.initial checked.evidence.trace
      checked.verified.execution.history.final := by
  rw [<- checked.verified.traceMatches]
  exact checked.verified.apiTrace

/-- Acceptance cannot substitute proof expectations for the contract named by
    the audited specification and binding. -/
theorem CheckedExecution.contractDeterminesClaim (checked : CheckedExecution) :
    checked.proofExit =
        (Contract.expected checked.behavior checked.count
          checked.claim.script).exit /\
      checked.proofStdout =
        (Contract.expected checked.behavior checked.count
          checked.claim.script).stdout := by
  rw [<- checked.contractDefinition]
  exact checked.proofMatchesContract

end Gnosis.Verifier
