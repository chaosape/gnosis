import Verifier.DriverReplacement
import Verifier.ReaderExport
import Verifier.FileExport
import Verifier.HeapBuild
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

private def report : Except String String -> IO UInt32
  | .ok text => do IO.println text; return 0
  | .error m => do IO.eprintln s!"gnosis-replay: {m}"; return Limits.status m

private inductive Mode where
  | source | executions | loops | scan | driver
  deriving BEq

private def run (args : List String) (depth : Nat) (out : Option Ground.Output := none)
    (mode : Mode := .source) (compare : Option (Prod String (Prod String String)) := none) : IO UInt32 := do
  if let "--memory" :: rest := args then
    if mode == .loops || mode == .scan || mode == .driver then return 2
    let [impl,spec,binding,proof,ir] := rest | do
      IO.eprintln "usage: gnosis-replay --memory IMPL SPEC BIND PROOF IR"
      return 2
    if depth != Limits.depth then
      IO.eprintln "custom fuel is unsupported for memory replay"
      return 2
    match MemoryWorkflow.Build.build (<- Limits.read impl) (<- Limits.read spec)
        (<- Limits.read binding) (<- Limits.read proof) (some (<- Limits.read ir)) with
    | .error m => return <- report (.error m)
    | .ok (.mk _ a) =>
      if mode == .executions then return <- report (FileProof.Export.memory a)
      if let some req := out then return <- report (a.certificate.output "memory" req)
      return <- report (.ok "accepted memory claims and exact emitted IR")
  let review :: impl :: proof :: ir :: opts := args | do
    IO.eprintln "usage: gnosis-replay [--fuel N] [--driver [--compare IMPL PROOF IR] | --file-proof [--loops | --scan] | --section | --claim KEY | --proof KEY] REVIEW IMPL PROOF IR [--cli IMPL SPEC BIND PROOF] [--lemmas SPEC PROOF]..."
    IO.eprintln "       gnosis-replay [--file-proof | --section | --claim KEY | --proof KEY] --memory IMPL SPEC BIND PROOF IR"
    return 2
  let (provider,rest) <- match opts with
    | "--cli" :: i :: s :: b :: p :: more => do
      let files : Release.Provider := .mk (<- Limits.read i) (<- Limits.read s)
        (<- Limits.read b) (<- Limits.read p)
      pure (some files,more)
    | _ => pure (none,opts)
  let lib <- libraries [] rest
  let reviewed <- Limits.read review
  match Release.check reviewed (<- Limits.read impl) (<- Limits.read proof)
      (<- Limits.read ir) provider lib depth with
  | .ok r =>
    if mode == .driver then
      if let some (alt,evidence,file) := compare then
        match Release.check reviewed (<- Limits.read alt) (<- Limits.read evidence)
            (<- Limits.read file) provider lib depth with
        | .error m => return <- report (.error m)
        | .ok s => return <- report (Release.Driver.compare r s)
      return <- report (Release.Driver.report r)
    if mode == .scan then return <- report (FileProof.Export.scan r depth)
    if mode == .loops then return <- report (FileProof.Export.loops r depth)
    if mode == .executions then return <- report (FileProof.Export.executions r depth)
    if let some req := out then return <- report (r.evidence.exportExecutions req)
    report (.ok "accepted reviewed claims and exact emitted IR")
  | .error m => report (.error m)

private def options (depth : Nat) : List String -> IO UInt32
  | "--driver" :: "--compare" :: impl :: proof :: ir :: rest =>
    run rest depth none .driver (some (impl,proof,ir))
  | "--driver" :: rest => run rest depth none .driver
  | "--file-proof" :: "--loops" :: rest => run rest depth none .loops
  | "--file-proof" :: "--scan" :: rest => run rest depth none .scan
  | "--file-proof" :: rest => run rest depth none .executions
  | "--section" :: rest => run rest depth (some .sectionText)
  | "--claim" :: key :: rest => run rest depth (some (.expected key))
  | "--proof" :: key :: rest => run rest depth (some (.evidence key))
  | args => run args depth

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--limits"] => IO.println Limits.describe; return 0
    | "--fuel" :: value :: rest =>
      if value.length <= 5 then
        if let some n := value.toNat? then
          if 0 < n && n <= Limits.depth then return <- options n rest
      IO.eprintln s!"expected fuel in 1..{Limits.depth}"
      return 2
    | _ => options Limits.depth args
  catch e =>
    IO.eprintln s!"gnosis-replay: {e}"
    return Limits.status e.toString
