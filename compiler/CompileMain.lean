import Compiler
import Compiler.Publish
import Language.Cli

open Gnosis.Compiler
open Gnosis.Language

def main (args : List String) : IO UInt32 := do
  let (implementation, output, provider) <- match args with
    | [impl, output] => pure (impl, output, none)
    | [impl, output, "--cli", path] => do
      match Cli.parseLibrary (<- IO.FS.readFile path) with
      | .error message =>
        IO.eprintln s!"gnosis-compile: {message}"
        IO.Process.exit 1
      | .ok lib => pure (impl, output, some lib)
    | _ =>
      IO.eprintln "usage: gnosis-compile IMPLEMENTATION OUTPUT [--cli Cli.impl]"
      IO.Process.exit 2
  if !(<- separateOutput output (implementation :: args.drop 3)) then
    IO.eprintln "gnosis-compile: expected a separate output file"
    return 2
  let program <- match Cli.application provider (<- IO.FS.readFile implementation) with
    | .error message =>
      IO.eprintln s!"gnosis-compile: {message}"
      IO.Process.exit 1
    | .ok parsed => pure parsed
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
          publish output text
          pure 0
