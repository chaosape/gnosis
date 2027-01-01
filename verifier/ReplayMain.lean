import Verifier.Release

open Gnosis.Verifier
open Gnosis.Prover.Reasoning

private def libraries (lib : Library) : List String -> IO Library
  | [] => pure lib
  | "--lemmas" :: spec :: proof :: rest => do
    match ReasoningProof.load (<- Limits.read spec) (<- Limits.read proof) lib with
    | .ok next => libraries next rest
    | .error m => throw (IO.userError m)
  | _ => throw (IO.userError "expected --lemmas SPEC PROOF")

private def run (args : List String) (depth : Nat) : IO UInt32 := do
  let review :: impl :: proof :: ir :: opts := args | do
    IO.eprintln "usage: gnosis-replay [--fuel N] REVIEW IMPL PROOF IR [--cli IMPL SPEC BIND PROOF] [--lemmas SPEC PROOF]..."
    return 2
  let (provider,rest) <- match opts with
    | "--cli" :: i :: s :: b :: p :: more => do
      let files : Release.Provider := .mk (<- Limits.read i) (<- Limits.read s)
        (<- Limits.read b) (<- Limits.read p)
      pure (some files,more)
    | _ => pure (none,opts)
  let lib <- libraries [] rest
  match Release.check (<- Limits.read review) (<- Limits.read impl) (<- Limits.read proof)
      (<- Limits.read ir) provider lib depth with
  | .ok _ =>
    IO.println "accepted reviewed claims and exact emitted IR"
    return 0
  | .error m =>
    IO.eprintln s!"gnosis-replay: {m}"
    return Limits.status m

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--limits"] => IO.println Limits.describe; return 0
    | "--fuel" :: value :: rest =>
      if value.length <= 5 then
        if let some n := value.toNat? then
          if 0 < n && n <= Limits.depth then return <- run rest n
      IO.eprintln s!"expected fuel in 1..{Limits.depth}"
      return 2
    | _ => run args Limits.depth
  catch e =>
    IO.eprintln s!"gnosis-replay: {e}"
    return Limits.status e.toString
