import Verifier.FileReader
import Verifier.LoopService
import Verifier.FileReplacement

open Gnosis.Verifier Gnosis.Verifier.FileProof Gnosis.Prover.Reasoning

private def describe {A : Type} (t : Ground.Theory A) : String :=
  let names := t.atoms.map Prod.fst
  String.intercalate "\n" (t.claims.map fun (key,g) =>
    "  " ++ key ++ " = " ++ Ground.conclusion names g)

open ApiTheory.Product (Device)

private def devices : List String -> IO (Except String (Prod (List Device) (List String)))
  | "--api" :: spec :: binding :: proof :: rest => do
    match ApiTheory.Product.device (<- Limits.read spec) (<- Limits.read binding) (<- Limits.read proof) with
    | .error m => return .error m
    | .ok d =>
      let tail <- devices rest
      return (do
        let (ds,files) <- tail
        return (d :: ds,files))
  | files => return .ok ([],files)

private def link {A D : Type} {t : Ground.Theory A} {rel : A -> D -> Prop} {pkt : Ground.Packet D}
    (ds : List Device) (r : Ground.Receipt t rel pkt) (calls : A -> Stream.Calls)
    (p : A -> Prop) (lift : forall a d, rel a d -> p a) : Except String Unit := do
  if ds.isEmpty then return ()
  let .up result <- Devices.check r ds calls p lift
  have _ := result.guarantee
  return ()

private def run (mode spec ir cert : String) (fuel : Nat) (other alternate : Option String) (ds : List Device) :
    Except String String := do
  if alternate.isSome && (other.isNone || (mode != "--loops" && mode != "--scan")) then
    throw "--using requires --compare with --loops or --scan"
  let (label,goals) <- match mode with
    | "--scan" => do
      if !ds.isEmpty then throw "scan replay does not support --api"
      let c <- FileProof.Reader.check spec ir cert fuel
      if let some file := other then
        let r <- FileProof.Reader.check spec file (alternate.getD cert) fuel
        if eq : c.packet.claims.premises = r.packet.claims.premises then
          have _ := c.replacement r eq
        else throw "scan premise mismatch"
      pure ("scan",describe c.plan.theory ++
        "\nEmpty argument list, all flags absent. Every finite read partition below 2^63 bytes and every declared output choice." ++
        "\nChecked framed buffer cleanup and output requests for the modeled services with EOF or error -1.")
    | "--loops" => do
      let c <- Loops.check spec ir cert fuel
      let mut note := "\nLoop paths have no length bound. Service replies and progress depend on the protocol."
      if let some file := other then
        let r <- Loops.check spec file (alternate.getD cert) fuel
        if eq : c.packet.claims.premises = r.packet.claims.premises then
          have _ := c.replacement r eq
          if all : c.theory.atoms.all (fun e => Stream.ProtocolLoop.Inclusion.eligible e.2) then
            have _ := c.sameService r eq all
            note := note ++ "\nBoth files admit the same completed interactions with the modeled buffer service."
          if !ds.isEmpty then
            let .up linked <- Loops.link (c.paired r eq) ds (Loops.Shared ir file)
              (fun _ _ h => Loops.shared h.1 h.2)
            have _ := linked.guarantee (fun _ h => h.1.live)
        else throw "loop premise mismatch"
      else
        if all : c.theory.atoms.all (fun e => Stream.ProtocolLoop.Inclusion.eligible e.2) then
          have _ := c.services all
          note := note ++ "\nChecked completed interactions and continuations between calls with the modeled buffer service."
        if !ds.isEmpty then
          let .up linked <- Loops.link c.evidence ds (Loops.Fact ir) (fun _ _ h => h)
          have _ := linked.guarantee (fun _ h => h.live)
      pure ("loops",describe c.theory ++ note)
    | "--executions" => do
      let c <- Streams.check spec ir cert fuel
      if let some file := other then
        let r <- Streams.check spec file cert fuel
        link ds (c.paired r) Stream.EntryCase.Family.calls (Streams.Shared ir file)
          (fun _ _ h => Streams.shared h.1 h.2)
      else
        link ds c.evidence Stream.EntryCase.Family.calls (Streams.Fact ir) (fun _ _ h => Streams.fact h)
      pure ("executions",describe c.theory)
    | "--memory" => do
      let c <- Heap.check spec ir cert fuel
      if let some file := other then
        let r <- Heap.check spec file cert fuel
        link ds (c.paired r) (fun a => a.calls.getD [])
          (Heap.Shared c.module r.module c.contract.limit) (fun _ _ h => Heap.shared h.1 h.2)
      else
        link ds c.evidence (fun a => a.calls.getD []) (Heap.Fact c.module c.contract.limit)
          (fun _ _ h => Heap.fact h)
      pure ("memory",describe c.contract.theory)
    | _ => throw "unsupported certificate mode"
  let subject := if other.isSome then "both decoded files with the same premises" else "decoded IR"
  let api := if ds.isEmpty then "" else
    "\nChecked service paths for " ++ String.intercalate ", " (ds.map fun d => d.checked.contract.ns)
  return "accepted " ++ label ++ " claims for " ++ subject ++ "\n" ++ goals ++ api ++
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
    let mut alternate := none
    if let "--using" :: path :: rest := files then
      alternate := some (<- Limits.read path)
      files := rest
    let (ds,paths) <- match <- devices files with
      | .error m => do
        IO.eprintln s!"gnosis-file-check: {m}"
        return Limits.status m
      | .ok data => pure data
    let [mode,spec,ir,cert] := paths | do
      IO.eprintln "usage: gnosis-file-check [--fuel N] [--compare OTHER_IR [--using OTHER_CERT]] [--api SPEC BIND PROOF]... (--executions | --loops | --scan | --memory) SPEC IR CERT"
      return 2
    match run mode (<- Limits.read spec) (<- Limits.read ir) (<- Limits.read cert) fuel other alternate ds with
    | .ok msg => IO.println msg; return 0
    | .error msg => IO.eprintln s!"gnosis-file-check: {msg}"; return Limits.status msg
  catch e =>
    IO.eprintln s!"gnosis-file-check: {e}"
    return Limits.status e.toString
