import Verifier.Workflow

open Gnosis.Verifier

def main (args : List String) : IO UInt32 := do
  match args with
  | [implementation, specification, binding, proof] => do
      let implementationText <- IO.FS.readFile implementation
      let specificationText <- IO.FS.readFile specification
      let bindingText <- IO.FS.readFile binding
      let proofText <- IO.FS.readFile proof
      match verifySources implementationText specificationText bindingText proofText with
      | .error message =>
          IO.eprintln s!"gnosis-workflow: {message}"
          pure 1
      | .ok result =>
          IO.println s!"accepted {result.program.entry}: typed source and {result.executions.length} listed executions checked"
          pure 0
  | _ =>
      IO.eprintln "usage: gnosis-workflow IMPL SPEC BIND PROOF"
      pure 2
