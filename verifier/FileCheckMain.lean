import Verifier.FileReplacement

open Gnosis.Verifier Gnosis.Verifier.FileProof Gnosis.Prover.Reasoning

private def describe {A : Type} (t : Ground.Theory A) : String :=
  let names := t.atoms.map Prod.fst
  String.intercalate "\n" (t.claims.map fun (key,g) =>
    "  " ++ key ++ " = " ++ Ground.conclusion names g)

private def run (mode spec ir cert : String) (fuel : Nat) (other : Option String) :
    Except String String := do
  let (label,goals) <- match mode with
    | "--executions" => do
      let c <- Streams.check spec ir cert fuel
      if let some file := other then
        let r <- Streams.check spec file cert fuel
        have _ := c.replacement r
        pure ()
      pure ("executions",describe c.theory)
    | "--memory" => do
      let c <- Heap.check spec ir cert fuel
      if let some file := other then
        let r <- Heap.check spec file cert fuel
        have _ := c.replacement r
        pure ()
      pure ("memory",describe c.contract.theory)
    | _ => throw "unsupported certificate mode"
  let subject := if other.isSome then "both decoded files with the same evidence" else "decoded IR"
  return "accepted " ++ label ++ " claims for " ++ subject ++ "\n" ++ goals ++
    "\nOnly the named section and declared schedules. Excludes source, other sections and native execution."

def main (args : List String) : IO UInt32 := do
  try
    let mut fuel := Limits.depth
    let mut files := args
    if let "--fuel" :: value :: rest := args then
      if value.length > 5 || value.toNat?.getD 0 == 0 || value.toNat?.getD 0 > Limits.depth then
        IO.eprintln s!"expected fuel in 1..{Limits.depth}"
        return 2
      fuel := value.toNat?.getD 0
      files := rest
    let mut other := none
    if let "--compare" :: path :: rest := files then
      other := some (<- Limits.read path)
      files := rest
    let [mode,spec,ir,cert] := files | do
      IO.eprintln "usage: gnosis-file-check [--fuel N] [--compare OTHER_IR] (--executions | --memory) SPEC IR CERT"
      return 2
    match run mode (<- Limits.read spec) (<- Limits.read ir) (<- Limits.read cert) fuel other with
    | .ok msg => IO.println msg; return 0
    | .error msg => IO.eprintln s!"gnosis-file-check: {msg}"; return Limits.status msg
  catch e =>
    IO.eprintln s!"gnosis-file-check: {e}"
    return Limits.status e.toString
