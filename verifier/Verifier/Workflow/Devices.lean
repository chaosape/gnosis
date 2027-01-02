import Verifier.Workflow.Common
import Verifier.ApiProduct

/-! Finite device contracts, provider refinement and program linkage.
The last check compares the exact emitted IR before using the device proof. -/
namespace Gnosis.Verifier.Workflow

private def checkDevices {i s b p : String} (program : Stream.Executions.Verified i s b p)
    (ds : List ApiTheory.Product.Device) (ir : String) : Except String Unit := do
  match h : program.emit with
  | .error msg => throw msg
  | .ok text =>
    if same : text = ir then
      have exactFile := h.trans (congrArg Except.ok same)
      match ds with
      | [d] => discard <| ApiTheory.checkProgramLink program d.link ir exactFile
      | _ => discard <| ApiTheory.Product.check program ds ir exactFile
    else throw "supplied IR differs from checked program"

def programApis (args : List String) : IO UInt32 := do
  let fields := args.takeWhile (fun x => x != "--program")
  let ["--program",impl,claims,mapping,derivation,file] := args.drop fields.length
    | return <- failWith "expected --program IMPL SPEC BIND PROOF FILE.ll" 2
  match <- CommandLine.readDevices fields with
  | .error msg => failWith msg
  | .ok ([], _) => failWith "expected --api SPEC BIND PROOF" 2
  | .ok (_, _ :: _) => failWith "expected another --api SPEC BIND PROOF" 2
  | .ok (ds, []) =>
    match Stream.Executions.verify (<- Limits.read impl) (<- Limits.read claims)
        (<- Limits.read mapping) (<- Limits.read derivation) with
    | .error msg => failWith msg
    | .ok program =>
      match checkDevices program ds (<- Limits.read file) with
      | .error msg => failWith msg
      | .ok _ =>
        for d in ds do reportTheory s!"{d.checked.contract.ns} API claim" d.checked.contract.theory
        reportTheory "execution claim" program.contract.theory
        let names := String.intercalate ", " (ds.map fun d => d.checked.contract.ns)
        IO.println s!"  {program.contract.ns} matches {names} on established execution schedules and exact emitted IR"
        if let some plan := program.contract.loops then
          reportTheory "loop claim" plan
          IO.println "  includes every finite path to exit under established loop protocols"
        IO.println "  initial argument probes are separate. Excludes other replies, liveness and native conformance."
        return 0

def provider (spec binding proof model evidence : String) : IO UInt32 := do
  match ApiTheory.verify (<- Limits.read spec) (<- Limits.read proof) with
  | .error msg => failWith msg
  | .ok api =>
    match ApiTheory.verify (<- Limits.read model) (<- Limits.read evidence) with
    | .error msg => failWith s!"provider: {msg}"
    | .ok provider =>
      match ApiTheory.link api.contract provider.contract (<- Limits.read binding) with
      | .error msg => failWith msg
      | .ok _ =>
        reportTheory "API claim" api.contract.theory
        reportTheory "provider claim" provider.contract.theory
        IO.println s!"  {provider.contract.ns} refines {api.contract.ns} for finite modeled traces"
        IO.println "  excludes progress, availability and native conformance"
        return 0

def external (spec binding proof : String) : IO UInt32 := do
  match ApiTheory.verify (<- Limits.read spec) (<- Limits.read proof) with
  | .error msg => failWith msg
  | .ok api =>
    match ApiTheory.external api.contract (<- Limits.read binding) with
    | .error msg => failWith msg
    | .ok link =>
      reportTheory "API claim" api.contract.theory
      for (key,target) in link.table do
        IO.println s!"  {key} = {target.signature.name} ({target.signature.symbol})"
      IO.println "  checked stream signatures only. External behavior is assumed."
      return 0

def api (spec proof : String) : IO UInt32 := do
  match ApiTheory.verify (<- Limits.read spec) (<- Limits.read proof) with
  | .error msg => failWith msg
  | .ok v =>
    reportTheory "API claim" v.contract.theory
    IO.println "  covers the declared transition relation. Runtime conformance is external."
    return 0

end Gnosis.Verifier.Workflow
