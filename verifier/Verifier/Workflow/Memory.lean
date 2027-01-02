import Verifier.Workflow.Common
import Verifier.HeapBuild
import Compiler.Publish

/-! The source-only check chooses a verifier by the declared effects.
Emission and replay additionally check the decoded heap instructions. -/
namespace Gnosis.Verifier.Workflow

open Gnosis.Compiler (publish separateOutput)

def memoryIR (impl spec binding proof mode file : String) : IO UInt32 := do
  if mode != "--check" && mode != "--emit" then return <- failWith "expected --check or --emit" 2
  if mode == "--emit" && !(<- separateOutput file [impl,spec,binding,proof]) then
    return <- failWith "expected a separate output file" 2
  let existing <- if mode == "--check" then some <$> Limits.read file else pure none
  match MemoryWorkflow.Build.build (<- Limits.read impl) (<- Limits.read spec)
      (<- Limits.read binding) (<- Limits.read proof) existing with
  | .error msg => failWith msg
  | .ok (.mk ir a) =>
    if mode == "--emit" then publish file ir
    reportTheory "memory claim" a.input.contract.theory
    IO.println s!"  {a.input.source.moduleName}.{a.input.name}, checked ML and decoded heap IR"
    IO.println "  Same ordered effects, result and cleanup for proved cases. Excludes native execution."
    return 0

def memory (impl spec binding proof : String) : IO UInt32 := do
  let source <- Limits.read impl
  let text <- Limits.read spec
  let mapping <- Limits.read binding
  let evidence <- Limits.read proof
  match h : MemoryWorkflow.parseSpec text with
  | .error msg => failWith msg
  | .ok c =>
    if c.theory.atoms.any (fun a => a.2.calls.isSome) then
      match MemoryWorkflow.Mixed.verify source text mapping evidence c h with
      | .error msg => failWith msg
      | .ok v =>
        reportTheory "memory claim" v.contract.theory
        IO.println s!"  {v.source.moduleName}.{v.name}, checked ML control, ordered heap and service paths, cleanup"
        IO.println "  declared inputs and replies only. Excludes native execution."
        return 0
    else
      match MemoryWorkflow.verify source text mapping evidence with
      | .error msg => failWith msg
      | .ok v =>
        reportTheory "memory claim" v.contract.theory
        IO.println s!"  {v.source.fn.name}, checked ML, allocator limit {v.contract.limit}, modeled cases only"
        return 0

end Gnosis.Verifier.Workflow
