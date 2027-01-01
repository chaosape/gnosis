import Compiler.IRAgreement
import Compiler.Frames
import Compiler.NamedExecution
import Language.Cli
import Verifier.StatementCoverage

/-! Optional integration with the separate utilities checkout. Replay
exact event lists through the finite-frame block, named, flat and
decoded file evaluators. These concrete samples
do not discharge the Linux ABI or the surrounding driver obligations. -/
open Gnosis.Compiler.Machine

private def stream (root : System.FilePath) (lib : Gnosis.Language.Cli.Library) (name : String) : IO Code := do
  let src <- IO.FS.readFile (root / name / (name ++ ".impl"))
  let ast <- IO.ofExcept (Gnosis.Language.Cli.application (some lib) src)
  let .up _ <- IO.ofExcept (Gnosis.Verifier.Stream.Statement.checkCoverage ast)
  IO.println s!"PASS {name} SL coverage for all {ast.functions.length} linked source functions"
  return lower ast

private def check (caseName : String) (p : Code) (cs : List Event) (result : BitVec 32)
    (argc : BitVec 32 := 0) : IO Unit := do
  let image <- IO.ofExcept (Named.build p)
  let ir <- IO.ofExcept (Named.text image.code)
  let some file := IR.run ir image.code.entry [.w32 argc] 3000
    | throw (IO.userError ("cannot decode module " ++ caseName))
  let flat := Named.Flat.execute image.code [.w32 argc] 3000
  let tree := Named.execute image.code [.w32 argc] 1500
  let t := Blocks.Frames.execute (Blocks.lower p) [.w32 argc] 1500
  let status := fun (trace : Trace Word) => match trace.follow cs with
    | some (.done (.w32 rc)) => some rc
    | _ => none
  if status file != status tree then throw (IO.userError ("IR file disagreement " ++ caseName))
  if status flat != status tree then throw (IO.userError ("flat target disagreement " ++ caseName))
  if status tree != status t then throw (IO.userError ("target disagreement " ++ caseName))
  match status tree with
  | some rc =>
    if rc != result then throw (IO.userError ("wrong status " ++ caseName))
    IO.println s!"PASS decoded file, flat, selected and block machines, {caseName}, {cs.length} exact requests and status {rc.toNat}"
  | _ => throw (IO.userError ("incorrect requests " ++ caseName))

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected path to gnosis-linux-utilities")
  let src <- IO.FS.readFile "libraries/cli/Cli.impl"
  let lib <- IO.ofExcept (Gnosis.Language.Cli.parseLibrary src)
  let cat <- stream root lib "cat"
  let wc <- stream root lib "wc"
  let alloc := Event.mk "gnosis_buffer_new" [.w64 65536] (.w64 7)
  let free := Event.mk "gnosis_buffer_free" [.w64 7] .void
  let report := Event.mk "gnosis_report_error" [.w32 0] .void
  let read := fun n =>
    Event.mk "gnosis_stream_read" [.w32 0, .w64 7, .w64 65536] (.w64 n)
  let write := fun offset len n =>
    Event.mk "gnosis_stream_write" [.w32 1, .w64 7, .w64 offset, .w64 len] (.w64 n)
  let byte := fun idx b => Event.mk "gnosis_buffer_byte" [.w64 7, .w64 idx] (.w64 b)
  let put := fun n => Event.mk "gnosis_stream_put_int" [.w32 1, .w64 n] (.w32 0)
  let sep := fun n => Event.mk "gnosis_stream_put_byte" [.w32 1, .w64 n] (.w32 0)
  check "cat selector on empty argv" {cat with entry := "gnosis_inputs"} [] 1
  let select := Event.mk "gnosis_select_inputs" [.w32 1] (.w32 0)
  check "cat rejected view" cat [{select with answer := .w32 0xffffffff}] 1
  check "cat allocation failure" cat [select, {alloc with answer := .w64 0xffffffffffffffff}, report] 1
  check "cat partial write" cat [select, alloc, read 5, write 0 5 2, write 2 3 3, read 0, free] 0
  check "cat refused suffix" cat [select, alloc, read 5, write 0 5 2, write 2 3 0, report, free] 1
  -- Raw arguments ["--", "file"]. The selector only reads slot 1.
  -- The driver shifts once and the copy entry opens the new slot 1.
  let arg := fun k v => Event.mk "gnosis_arg_byte" [.w32 1, .w64 k] (.w64 v)
  let probes := [arg 0 45, arg 1 45, arg 0 45, arg 1 45, arg 2 0xffffffffffffffff]
  let shifted := Event.mk "gnosis_select_inputs" [.w32 2] (.w32 1)
  let acquire := Event.mk "gnosis_open_input_arg" [.w32 1] (.w32 4)
  let eof := Event.mk "gnosis_stream_read" [.w32 4, .w64 7, .w64 65536] (.w64 0)
  let close := Event.mk "gnosis_stream_close" [.w32 4] (.w32 0)
  check "cat explicit selection and open" cat (probes ++ [shifted, alloc, acquire, eof, close, free]) 0 2
  -- Two reads split the word abc. The final d has no trailing newline.
  let data := [alloc, read 2, byte 0 97, byte 1 98, read 3, byte 0 99, byte 1 10, byte 2 100,
      read 0, put 1, sep 32, put 2, sep 32]
  check "wc word crossing reads" wc (data ++ [put 5, sep 10, free]) 0
  check "wc output failure" wc (data ++ [put 5, {sep 10 with answer := .w32 0xffffffff}, report, free]) 1
