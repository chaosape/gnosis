import Verifier.Limits
import Verifier.ReasoningProof
import Verifier.DevicePath

/-! Shared input handling for source verification and certificate replay.
Each reader consumes just its own leading options. The caller checks the
remaining arguments against the grammar for the selected command. -/
namespace Gnosis.Verifier.CommandLine

open Gnosis.Prover.Reasoning
open ApiTheory.Product (Device)

/-- Validate the decimal spelling before converting an unbounded Nat. -/
def withFuel (args : List String) (run : Nat -> List String -> IO UInt32) : IO UInt32 := do
  let "--fuel" :: value :: rest := args | return <- run Limits.depth args
  if value.length <= 5 then
    if let some n := value.toNat? then
      if 0 < n && n <= Limits.depth then return <- run n rest
  IO.eprintln s!"expected fuel in 1..{Limits.depth}"
  return 2

/-- Earlier proof libraries are available to later imports in command order. -/
def readLemmas (args : List String) (lib : Library := []) :
    IO (Except String (Prod Library (List String))) := do
  let "--lemmas" :: spec :: proof :: rest := args | return .ok (lib, args)
  match ReasoningProof.load (<- Limits.read spec) (<- Limits.read proof) lib with
  | .error msg => return .error s!"{spec}, {proof}: {msg}"
  | .ok next => readLemmas rest next

/-- Read each bound device once. Its position determines the order of the
states in the product, so do not reorder even independent devices. -/
def readDevices : List String -> IO (Except String (Prod (List Device) (List String)))
  | "--api" :: spec :: binding :: proof :: rest => do
    match ApiTheory.Product.device (<- Limits.read spec) (<- Limits.read binding)
        (<- Limits.read proof) with
    | .error msg => return .error s!"{spec}: {msg}"
    | .ok d => return (<- readDevices rest).map fun (ds, files) => (d :: ds, files)
  | "--api" :: _ => return .error "incomplete API arguments"
  | files => return .ok ([], files)

end Gnosis.Verifier.CommandLine
