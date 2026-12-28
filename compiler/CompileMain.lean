import Compiler
import Language.RandomSum
import Language.Source

open Gnosis.Compiler
open Gnosis.Language

def main (args : List String) : IO UInt32 := do
  let (program, output) <- match args with
    | [implementation, output] => do
        let text <- IO.FS.readFile implementation
        match Gnosis.Language.Source.parseProgram text with
        | .error message =>
            IO.eprintln s!"gnosis-compile: {message}"
            IO.Process.exit 1
        | .ok parsed => pure (parsed, output)
    | [output] => pure (Gnosis.Language.RandomSum.program, output)
    | _ =>
        IO.eprintln "usage: gnosis-compile [IMPLEMENTATION] OUTPUT"
        IO.Process.exit 2
  match checkProgram program with
  | .error message =>
      IO.eprintln s!"gnosis-compile: {message}"
      pure 1
  | .ok () =>
      match compileProgram program with
      | .error message =>
          IO.eprintln s!"gnosis-compile: {message}"
          pure 1
      | .ok text =>
          IO.FS.writeFile output text
          pure 0
