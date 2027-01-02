import Verifier.Workflow.Common
import Verifier.Review

/-! Generate a review snapshot from the specification, binding and
declared imports alone. No implementation or proof input is available here. -/
namespace Gnosis.Verifier.Workflow

open Gnosis.Verifier.Review

def interfaceText (spec bind : String) (rest : List String) : IO UInt32 := do
  let some files := imports rest
    | IO.eprintln "expected --import FILE for each library"; return 2
  let specification <- Limits.read spec
  let mapping <- Limits.read bind
  if Stream.Commands.recognizes specification then
    if !files.isEmpty then return <- failWith "unexpected command dependency" 2
    match Stream.Commands.parseSpec specification with
    | .error msg => return <- failWith msg
    | .ok c =>
      if let .error msg := Stream.Commands.parseBind c mapping then return <- failWith msg
      IO.print (commandSnapshot specification mapping c)
      return 0
  if Stream.Executions.recognizes specification then
    if !files.isEmpty then return <- failWith "unexpected execution dependency" 2
    match Stream.Executions.parseSpec specification with
    | .error msg => return <- failWith msg
    | .ok c =>
      if let .error msg := Stream.Executions.parseBind c mapping then return <- failWith msg
      IO.print (executionSnapshot specification mapping c)
      return 0
  if Stream.BufferSource.recognizes specification then
    if !files.isEmpty then return <- failWith "buffer specifications use the built-in service" 2
    match Stream.BufferSource.parseSpec specification with
    | .error msg => return <- failWith msg
    | .ok c =>
      if let .error msg := Stream.BufferSource.parseBind c mapping then return <- failWith msg
      IO.print (bufferSnapshot specification mapping c)
      return 0
  if Stream.Scan.isScan specification then
    if !files.isEmpty then return <- failWith "scans do not support external imports" 2
    match Stream.Scan.resolve specification mapping with
    | .error msg => return <- failWith msg
    | .ok c =>
      IO.print (scanSnapshot specification mapping c)
      return 0
  match Stream.Copy.Interface.resolve specification mapping
      (<- files.mapM (fun file : String => Limits.read file)) with
  | .ok checked => IO.print checked.render; return 0
  | .error message => IO.eprintln s!"gnosis-workflow: {message}"; return 1

end Gnosis.Verifier.Workflow
