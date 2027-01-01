import Lean.Util.Path

namespace Gnosis.Compiler

def separateOutput (output : String) (inputs : List String) : IO Bool := do
  if output.startsWith "--" || inputs.contains output then return false
  if <- (System.FilePath.mk output).pathExists then
    let actual <- IO.FS.realPath output
    for path in inputs do
      if <- (System.FilePath.mk path).pathExists then
        if actual == (<- IO.FS.realPath path) then return false
  return true

/-- Check the exact temporary module before replacing the destination.
This is a native build check. It provides no semantic refinement proof. -/
def publish (file text : String) : IO Unit := do
  let temp := file ++ s!".tmp.{<- IO.Process.getPID}.{<- IO.monoNanosNow}"
  let handle <- IO.FS.Handle.mk temp .writeNew
  try
    handle.putStr text
    handle.flush
    let clang <- match <- IO.getEnv "CLANG" with
      | some path => pure path
      | none =>
        try
          let bundled := (<- Lean.findSysroot) / "bin" / "clang"
          if <- bundled.pathExists then pure bundled.toString else pure "clang"
        catch _ => pure "clang"
    let path <- IO.FS.realPath temp
    let check <- IO.Process.output {
      cmd := clang, args := #["-x", "ir", "-c", path.toString, "-o", "/dev/null"] }
    if check.exitCode != 0 then
      throw (IO.userError s!"Clang rejected the generated module\n{check.stderr}")
    IO.FS.rename temp file
  catch e =>
    IO.FS.removeFile temp
    throw e

end Gnosis.Compiler
