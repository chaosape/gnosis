import Verifier.Execution
import Language.Interpreter
import Language.Source

open Gnosis.Language
open Gnosis.Verifier

def selectProgram (args : List String) : IO (Prod Program (List String)) := do
  match args with
  | "--impl" :: path :: rest => do
      let text <- IO.FS.readFile path
      match Gnosis.Language.Source.parseProgram text with
      | .error message =>
          IO.eprintln s!"gnosis-verify: {message}"
          IO.Process.exit 1
      | .ok parsed => pure (parsed, rest)
  | _ =>
      IO.eprintln "usage: gnosis-verify --impl FILE COUNT EXIT [DRAW ...]"
      IO.Process.exit 2

def main (args : List String) : IO UInt32 := do
  let (selected, claimArgs) <- selectProgram args
  match claimArgs with
  | countText :: exitText :: drawTexts =>
      let parsedDraws := drawTexts.map (fun text => text.toInt?.map Int32.ofInt)
      match countText.toNat?, exitText.toInt?, parsedDraws.all (fun value => value.isSome) with
      | some count, some expected, true =>
          if count > 4294967295 then
            IO.eprintln "gnosis-verify: count out of range"
            pure 2
          else
            let script : Script := { drawReplies := (parsedDraws.filterMap id).map DrawReply.ok }
            let run := runWithFuel selected [.u32 (UInt32.ofNat count)] script defaultFuel
            let claim : ExecutionClaim := {
              program := selected
              entryArgs := [.u32 (UInt32.ofNat count)]
              script := script
              expectedExit := Int32.ofInt expected
              expectedStdout := run.stdout }
            match checkEvidence claim { trace := run.trace } with
            | some verified =>
                IO.println s!"accepted exit={reprStr verified.run.outcome} trace={verified.run.trace.length}"
                pure 0
            | none =>
                IO.eprintln "rejected"
                pure 1
      | _, _, _ =>
          IO.eprintln "usage: gnosis-verify --impl FILE COUNT EXIT [DRAW ...]"
          pure 2
  | _ =>
      IO.eprintln "usage: gnosis-verify --impl FILE COUNT EXIT [DRAW ...]"
      pure 2
