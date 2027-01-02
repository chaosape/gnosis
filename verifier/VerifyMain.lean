import Verifier.Execution
import Language.Source

/-! Check one scripted run against caller-supplied expectations.
This command makes no claim about other inputs or service schedules. -/
open Gnosis.Language
open Gnosis.Verifier

private def usage := "usage: gnosis-verify --impl FILE COUNT EXIT [--stdout FILE] [DRAW ...]"

private def arguments (count exitCode : String) (draws : List String) :
    Except String (Prod UInt32 (Prod Int32 (List DrawReply))) := do
  let n <- Source.parseUInt32 count
  let status <- Source.parseInt32 exitCode
  let values <- draws.mapM Source.parseInt32
  return (n, status, values.map DrawReply.ok)

private def reject (msg : String) (code : UInt32) : IO UInt32 := do
  IO.eprintln s!"gnosis-verify: {msg}"
  return code

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then IO.println usage; return 0
  let "--impl" :: path :: count :: exitCode :: rest := args | return <- reject usage 2
  let (output, draws) <- match rest with
    | "--stdout" :: file :: more => pure (some file, more)
    | _ => pure (none, rest)
  match arguments count exitCode draws with
  | .error msg => reject msg 2
  | .ok (n, status, replies) =>
    match Source.parseProgram (<- IO.FS.readFile path) with
    | .error msg => reject msg 1
    | .ok program =>
      let expected <- match output with
        | none => pure []
        | some file => pure (<- IO.FS.readBinFile file).data.toList
      let claim : ExecutionClaim := {
        program, entryArgs := [.u32 n], script := { drawReplies := replies }
        expectedExit := status, expectedStdout := expected }
      -- The trace is a replay witness. Only the caller sets the expected result.
      match runChecked program claim.entryArgs claim.script claim.fuel with
      | .error msg => reject msg 1
      | .ok run =>
        match checkEvidence claim { trace := run.trace } with
        | some verified =>
          IO.println s!"accepted scripted replay exit={status} stdout={expected.length} trace={verified.run.trace.length}"
          return 0
        | none => reject "scripted execution disagrees with the claim" 1
