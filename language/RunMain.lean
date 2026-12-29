import Language.Interpreter
import Language.Source

open Gnosis.Language

def parseNat (text : String) : Option Nat := text.toNat?

def parseSigned (text : String) : Option Int32 := do
  let value <- text.toInt?
  if value < -2147483648 || value > 2147483647 then
    none
  else
    some (Int32.ofInt value)

def parseArgs (args : List String) : Option (Prod UInt32 (List Int32)) := do
  match args with
  | countText :: drawTexts =>
      let count <- parseNat countText
      if count > 4294967295 then none else
      let draws <- drawTexts.mapM parseSigned
      some (UInt32.ofNat count, draws)
  | [] => none

def selectProgram (args : List String) : IO (Prod Program (List String)) := do
  match args with
  | "--impl" :: path :: rest => do
      let text <- IO.FS.readFile path
      match Gnosis.Language.Source.parseProgram text with
      | .error message =>
          IO.eprintln s!"gnosis-run: {message}"
          IO.Process.exit 1
      | .ok parsed => pure (parsed, rest)
  | _ =>
      IO.eprintln "usage: gnosis-run --impl FILE COUNT [DRAW ...]"
      IO.Process.exit 2

def main (args : List String) : IO UInt32 := do
  let (selected, runArgs) <- selectProgram args
  match parseArgs runArgs with
  | none =>
      IO.eprintln "usage: gnosis-run --impl FILE COUNT [DRAW ...]"
      pure 2
  | some (count, draws) =>
      match runChecked selected [.u32 count] { drawReplies := draws.map DrawReply.ok } defaultFuel with
      | .error message =>
          IO.eprintln s!"gnosis-run: {message}"
          pure 1
      | .ok result =>
          let code := match result.outcome with
            | .returned (.i32 value) => value.toInt
            | .failed _ => 99
            | _ => 98
          let mut bytes : List UInt8 := []
          for byte in result.stdout do
            bytes := bytes ++ [byte]
          if result.heap.isEmpty && result.openRng.isNone then
            IO.print (String.ofList (bytes.map (fun byte => Char.ofNat byte.toNat)))
          pure (UInt32.ofNat code.toNat)
