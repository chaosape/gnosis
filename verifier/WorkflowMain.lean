import Verifier.StreamGuarantee
import Verifier.StreamReplay
import Compiler

open Gnosis.Verifier

private def proveStreams (implementation specification binding proof : String)
    (dependencies : List String := []) (output : Option String := none) : IO UInt32 := do
  match Stream.Copy.verify implementation specification binding proof dependencies with
  | .error message =>
    IO.eprintln s!"gnosis-workflow: {message}"
    return 1
  | .ok result =>
    if let some file := output then
      match result.emit Gnosis.Compiler.compileProgram with
      | .error message => IO.eprintln s!"gnosis-workflow: {message}"; return 1
      | .ok artifact => IO.FS.writeFile file artifact.ir
    for b in result.bindings do
      let some contract := result.contracts.find? (fun s => s.name == b.contract)
        | throw (IO.userError s!"missing verified contract '{b.contract}'")
      let target := Gnosis.Language.Tokens.qualify b.moduleName b.entry
      IO.println s!"proved {contract.name} for {target} over all admitted finite sessions within the declared bounds"
      for claim in contract.claims do
        IO.println s!"  checked {claim.name}"
    return 0

private def imports : List String -> Option (List String)
  | [] => some []
  | "--import" :: file :: more => (imports more).map (fun xs => file :: xs)
  | _ => none

def main (args : List String) : IO UInt32 := do
  match args with
  | "--build" :: impl :: spec :: bind :: proof :: output :: rest =>
    let some files := imports rest
      | IO.eprintln "expected --import FILE for each library"; return 2
    if ([impl,spec,bind,proof] ++ files).contains output || output == "--import" then
      IO.eprintln "expected a separate output file"
      return 2
    proveStreams (<- IO.FS.readFile impl) (<- IO.FS.readFile spec)
      (<- IO.FS.readFile bind) (<- IO.FS.readFile proof)
      (<- files.mapM (fun file : String => IO.FS.readFile file)) (some output)
  | "--prove" :: impl :: spec :: bind :: proof :: rest =>
    let some files := imports rest
      | IO.eprintln "expected --import FILE for each library"; return 2
    proveStreams (<- IO.FS.readFile impl) (<- IO.FS.readFile spec)
      (<- IO.FS.readFile bind) (<- IO.FS.readFile proof) (<- files.mapM (fun file : String => IO.FS.readFile file))
  | ["--replay-streams", implementation, inputs, replies] =>
    match Stream.Replay.verify (<- IO.FS.readFile implementation)
        (<- IO.FS.readFile inputs) (<- IO.FS.readFile replies) with
    | .error message =>
      IO.eprintln s!"gnosis-workflow: {message}"
      return 1
    | .ok result =>
      IO.println s!"PASS {result.spec.cases.length} stream replay tests"
      return 0
  | [implementation, specification, binding, proof] =>
    proveStreams (<- IO.FS.readFile implementation) (<- IO.FS.readFile specification)
      (<- IO.FS.readFile binding) (<- IO.FS.readFile proof)
  | _ =>
    IO.eprintln "usage: gnosis-workflow --prove IMPL SPEC BIND PROOF [--import FILE]..."
    IO.eprintln "       gnosis-workflow --build IMPL SPEC BIND PROOF OUTPUT.ll [--import FILE]..."
    IO.eprintln "       gnosis-workflow IMPL SPEC BIND PROOF"
    IO.eprintln "       gnosis-workflow --replay-streams IMPL INPUTS REPLIES"
    pure 2
