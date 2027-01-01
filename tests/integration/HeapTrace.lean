import Verifier.HeapBuild

/-! Test adapter for the whole heap ABI. Produce C observers for the
declared service types and reference transcripts from decoded IR. -/
open Gnosis.Compiler Gnosis.Compiler.Machine Gnosis.Verifier
open Gnosis.Language Gnosis.Runtime.HeapABI

private def observer (s : IR.Signature) : String :=
  let ty := ctype s.result
  let names := s.inputs.zipIdx.map fun (_,i) => "a" ++ toString i
  let params := String.intercalate ", " (s.inputs.zipWith (fun t n => ctype t ++ " " ++ n) names)
  let args := String.intercalate ", " names
  let record := if s.result == .unit then names else names ++ ["result"]
  let print := record.map fun n => "    fprintf(stderr, \" %lld\", (long long)" ++ n ++ ");"
  let save := if s.result == .unit then "" else ty ++ " result = "
  let finish := if s.result == .unit then "" else "    return result;\n"
  let real := "__real_" ++ s.name
  ty ++ " " ++ real ++ "(" ++ params ++ ");\n" ++
    ty ++ " __wrap_" ++ s.name ++ "(" ++ params ++ ") {\n" ++
    "    " ++ save ++ real ++ "(" ++ args ++ ");\n" ++
    "    int saved = errno;\n    fputs(\"" ++ s.name ++ "\", stderr);\n" ++
    String.intercalate "\n" print ++ "\n    fputc('\\n', stderr);\n    errno = saved;\n" ++
    finish ++ "}\n"

private def signed : Word -> Except String String
  | .w32 w => pure (toString w.toInt)
  | .w64 w => pure (toString w.toInt)
  | _ => throw "unexpected heap ABI width"

private def line (e : Machine.Event) : Except String String := do
  let fields := if e.answer == .void then e.args else e.args ++ [e.answer]
  return String.intercalate " " (e.symbol :: (<- fields.mapM signed))

private def casesOf (dir : System.FilePath) (base ir : String) : IO Unit := do
  let .mk _ a <- IO.ofExcept (MemoryWorkflow.Build.build
    (<- Limits.read (base ++ ".impl")) (<- Limits.read (base ++ ".spec"))
    (<- Limits.read (base ++ ".bind")) (<- Limits.read (base ++ ".proof")) (some (<- Limits.read ir)))
  for (key,c) in a.input.contract.theory.atoms do
    if a.input.outline.selected.contains key then
      let tr := IR.execute a.module HeapIR.entry [.w64 c.input.toBitVec] Limits.depth
      let out <- IO.ofExcept (HeapIR.play Limits.depth
        (HeapIR.start a.input.contract.limit (c.calls.getD [])) tr)
      let events <- IO.ofExcept (out.tape.mapM line)
      let value <- IO.ofExcept (signed out.result)
      IO.FS.writeFile (dir / key) (String.intercalate "\n" (events ++ [value,""]))

def main (args : List String) : IO Unit := do
  let dir :: files := args | throw (IO.userError "expected a trace directory and source stems")
  let root := System.FilePath.mk dir
  let api := HeapIR.signatures
  -- Have the C compiler compare each generated signature with the
  -- declaration that was included by the corresponding implementation.
  let aliases := api.map fun s => "#define " ++ s.name ++ " __real_" ++ s.name ++ "\n"
  IO.FS.writeFile (root / "observe.c")
    (String.join aliases ++ "#include \"heap.h\"\n#include \"streams.h\"\n" ++
      "#include <errno.h>\n#include <stdio.h>\n" ++ String.join (api.map observer))
  IO.FS.writeFile (root / "observe.flags")
    (String.intercalate "\n" (api.map fun s => "-Wl,--wrap=" ++ s.name))
  for file in files do casesOf root ("examples/" ++ file ++ "/" ++ file) ("build/" ++ file ++ ".ll")
