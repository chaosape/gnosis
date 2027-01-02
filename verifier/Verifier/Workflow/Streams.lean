import Verifier.Workflow.Common
import Verifier.Review
import Verifier.FileInclusion
import Verifier.StreamGuarantee
import Compiler.Publish

/-! Check a stream program against its reviewed interface. The specification
selects the proof language. Report exactly the conclusions of that workflow.
Building and proving share the same checks before optional publication. -/
namespace Gnosis.Verifier.Workflow

open Gnosis.Verifier.Review
open Gnosis.Prover.Reasoning
open Gnosis.Compiler (publish separateOutput)

def reportContracts {impl spec mapping proof : String} {deps : List String}
    (result : Stream.Copy.Verified impl spec mapping proof deps) : IO UInt32 := do
  for b in result.bindings do
    let some contract := result.contracts.find? (fun s => s.name == b.contract)
      | throw (IO.userError s!"missing verified contract '{b.contract}'")
    let target := Gnosis.Language.Tokens.qualify b.moduleName b.entry
    IO.println s!"proved {contract.name} for {target} over all admitted finite sessions within the declared bounds"
    for claim in contract.claims do
      IO.println s!"  checked {claim.name}"
  return 0

def reportExits (t : Stream.Exits.Contract) : IO Unit := do
  reportTheory "CLI exit claim" t
  IO.println "  exit atoms use in-range arguments and independent byte replies"
  IO.println "  covers requests and status. Excludes delivery and native conformance."

def reportClaims (t : Stream.EntryCase.Theory) : IO Unit := do
  if !t.claims.isEmpty then
    reportTheory "execution claim" t
    IO.println "  execution atoms use the stated argument patterns and schedules in SL and both compiler models"
    IO.println "  schedules require legal modeled resources. Actual service choices and native conformance remain external."

def reportExamples (rows : List Stream.EntryCase) : IO Unit := do
  if !rows.isEmpty then
    IO.println s!"  checked {rows.length} reviewed entry executions in SL and both compiler models"
    IO.println "  replay uses the supplied replies with checked buffer and descriptor transitions"

def proveStreams (implementation specification binding proof : String)
    (dependencies : List String := []) (output : Option String := none)
    (review : Option String := none) (provider : Option Gnosis.Language.Cli.Library := none)
    (lemmas : Gnosis.Prover.Reasoning.Library := []) : IO UInt32 := do
  if Stream.Executions.recognizes specification then
    if !dependencies.isEmpty || provider.isSome then return <- failWith "unexpected execution dependency" 2
    if let some text := review then
      match Stream.Executions.parseSpec specification with
      | .error msg => return <- failWith msg
      | .ok contract =>
        if let .error msg := Stream.Copy.Interface.compareSnapshot (.mk specification binding [])
            (executionSnapshot specification binding contract) text then return <- failWith msg
    match Stream.Executions.verify implementation specification binding proof lemmas with
    | .error msg => return <- failWith msg
    | .ok v =>
      if let some file := output then
        match v.emit with
        | .error msg => return <- failWith msg
        | .ok ir => publish file ir
      reportClaims v.contract.theory
      for helper in v.contract.helpers do
        IO.println s!"  R checked helper {helper.name} for {helper.branches.length} cases with retained caller resources"
      if let some d := v.contract.loops then
        reportTheory "loop induction" d
        IO.println "  loop atoms quantify over finite paths to the declared exit for in-range argv"
        IO.println "  reply coverage is relative to each declared policy. Excludes unconditional termination and native conformance."
        let selected := v.inductionProof.map (fun o => o.proof.selected) |>.getD []
        for (name,atom) in d.atoms do
          unless selected.contains name do continue
          if let some (.countAny events) := atom.progress then
            let labels := events.map fun (op,r) =>
              match r with
              | none => op.signature.name
              | some (.i64 v) => s!"{op.signature.name} = {v}"
              | some (.i32 v) => s!"{op.signature.name} = {v}"
              | some _ => s!"{op.signature.name} = unit"
            IO.println s!"  {name} excludes infinite paths with finitely many [{String.intercalate ", " labels}] events"

        if output.isSome && d.atoms.all (fun e => Stream.ProtocolLoop.Inclusion.eligible e.2) then
          IO.println "  for in-range argv and sufficient capacity in the file interpreter,"
          IO.println "  every completed file trace with modeled buffer and byte services follows a checked protocol"
          IO.println "  success requires input EOF and equality of received and accepted bytes"
          IO.println "  every legal prefix between calls admits a completion from the same buffer state"
      return 0
  else if Stream.BufferSource.recognizes specification then
    if !dependencies.isEmpty || provider.isSome then
      IO.eprintln "gnosis-workflow: unexpected dependency in buffer workflow"
      return 2
    if let some text := review then
      match Stream.BufferSource.parseSpec specification with
      | .error msg => return <- failWith msg
      | .ok contract =>
        if let .error msg := Stream.Copy.Interface.compareSnapshot (.mk specification binding [])
            (bufferSnapshot specification binding contract) text then return <- failWith msg
    match Stream.BufferSource.verify implementation specification binding proof lemmas with
    | .error msg => return <- failWith msg
    | .ok v =>
      if let some file := output then
        match v.emit with
        | .error msg => return <- failWith msg
        | .ok ir => publish file ir
      IO.println s!"proved {v.policy.ns}.{v.policy.name} for gnosis_main on all i32 arguments"
      IO.println s!"  safety and exact return pairs under every allocator limit >= {v.policy.limit}"
      IO.println s!"  replayed {v.policy.cases.length} required executions. Excludes termination and native code."
      return 0
  if Stream.Scan.isScan specification then
    if !dependencies.isEmpty then
      IO.eprintln "gnosis-workflow: scans do not support external imports"
      return 2
    if let some text := review then
      match Stream.Scan.resolve specification binding with
      | .error msg => return <- failWith msg
      | .ok contract =>
        if let .error msg := Stream.Copy.Interface.compareSnapshot (.mk specification binding [])
            (scanSnapshot specification binding contract) text then return <- failWith msg
    match Stream.Scan.verify implementation specification binding proof provider lemmas with
    | .error msg => return <- failWith msg
    | .ok v =>
      if let some file := output then
        match v.emit with
        | .error msg => return <- failWith msg
        | .ok artifact => publish file artifact.ir
      if provider.isSome then IO.println "  checked the reference argument grammar against the specification"
      if !v.proofs.terms.isEmpty then
        IO.println "  R checked parsing for every successful leaf invocation within argv bounds"
        IO.println "  covers the option loop exit, cursor and slots. Later use of flags is outside this claim."
      reportExamples v.examples.rows
      reportClaims v.examples.theory
      IO.println s!"proved {v.contract.ns}.{v.contract.key} for the {v.contract.spec.names.active} loop of gnosis_main"
      IO.println "  all read partitions below 2^63 bytes, including EOF and read failure"
      if let some plan := v.contract.paths then
        reportTheory "entry path claim" plan.theory
        IO.println "  only the formulas above are certified. Each path atom has its own operand and reply domain."
        IO.println "  excludes unlisted service behavior, external delivery and native conformance"
      else
        IO.println "  this loop proof assumes the entry frame and byte service. Excludes driver and native code."
      if let some d := v.contract.exits then reportExits d
      if let some d := v.contract.fold then
        reportTheory "operand induction" d.theory
        IO.println "  operand atoms use their declared failures and modular i64 totals"
        IO.println "  assumes allocation success and bounded inputs. Excludes native conformance."
      return 0
  if !lemmas.isEmpty then return <- failWith "this workflow has no R proof section" 2
  let checked := do
    let i <- Stream.Copy.Interface.resolve specification binding dependencies
    if let some text := review then
      discard (i.compareReview text)
    i.verify implementation proof
  match checked with
  | .error message =>
    IO.eprintln s!"gnosis-workflow: {message}"
    return 1
  | .ok result =>
    if let some file := output then
      match result.emit Gnosis.Compiler.Machine.checked with
      | .error message => IO.eprintln s!"gnosis-workflow: {message}"; return 1
      | .ok artifact => publish file artifact.ir
    reportContracts result

def streamFiles (impl spec bind proof : String) (args : List String)
    (output : Option String := none) : IO UInt32 := do
  if let some file := output then
    if !(<- separateOutput file ([impl,spec,bind,proof] ++ args)) then
      return <- failWith "expected a separate output file" 2
  withLemmas args fun lemmas flags => do
    let some (review, files) := options flags
      | return <- failWith "expected optional --against FILE and --import FILE entries" 2
    proveStreams (<- Limits.read impl) (<- Limits.read spec)
      (<- Limits.read bind) (<- Limits.read proof)
      (<- files.mapM (fun file : String => Limits.read file)) output (<- reviewText review) none lemmas

end Gnosis.Verifier.Workflow
