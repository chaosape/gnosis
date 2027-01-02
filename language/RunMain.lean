import Language.Interpreter
import Language.Source

/-! Run the scripted u32 entry harness. This path supplies draw replies
from arguments. Linux stream programs use a different launcher. -/
open Gnosis.Language

private def usage := "usage: gnosis-run --impl FILE COUNT [DRAW ...]"

private def parseArgs : List String -> Option (Prod UInt32 (List Int32))
  | count :: draws => do
      return (<- (Source.parseUInt32 count).toOption, <- draws.mapM fun d => (Source.parseInt32 d).toOption)
  | [] => none

private def selectProgram (args : List String) : IO (Prod Program (List String)) := do
  match args with
  | "--impl" :: path :: rest => do
      let text <- IO.FS.readFile path
      match Gnosis.Language.Source.parseProgram text with
      | .error message =>
          IO.eprintln s!"gnosis-run: {message}"
          IO.Process.exit 1
      | .ok parsed => pure (parsed, rest)
  | _ =>
      IO.eprintln usage
      IO.Process.exit 2

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then IO.println usage; return 0
  let (selected, runArgs) <- selectProgram args
  match parseArgs runArgs with
  | none =>
      IO.eprintln usage
      pure 2
  | some (count, draws) =>
      match runChecked selected [.u32 count] { drawReplies := draws.map DrawReply.ok } defaultFuel with
      | .error message =>
          IO.eprintln s!"gnosis-run: {message}"
          pure 1
      | .ok result =>
          let code : UInt32 := match result.outcome with
            | .returned (.i32 value) => value.toUInt32
            | .failed _ => 99
            | _ => 98
          if result.heap.isEmpty && result.openRng.isNone then
            (<- IO.getStdout).write result.stdout.toByteArray
          pure code
