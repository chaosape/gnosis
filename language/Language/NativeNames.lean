import Language.Core

namespace Gnosis.Language

/-- These names belong to the launcher, intrinsic namespace and runtime.
gnosis_main is the sole application entry in the Linux ABI. -/
def nativeReserved (name : String) : Bool :=
  name.startsWith "llvm." ||
  ["main", "_start", "gnosis_alloc", "gnosis_release", "gnosis_rng_open",
   "gnosis_rng_draw", "gnosis_rng_close", "gnosis_stdout_write",
   "gnosis_format_decimal"].contains name ||
  StreamOp.all.any (fun op => op.signature.symbol == name)

def checkNativeName (name : String) : Except String Unit := do
  if nativeReserved name then throw s!"reserved native symbol '{name}'"

end Gnosis.Language
