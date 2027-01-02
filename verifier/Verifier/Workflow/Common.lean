import Verifier.CommandLine

/-! Shared command diagnostics, review options and R claim reporting.
Keep the conclusion separate from the list of proof premises. -/
namespace Gnosis.Verifier.Workflow

open Gnosis.Prover.Reasoning

def failWith (message : String) (code : UInt32 := 1) : IO UInt32 := do
  IO.eprintln s!"gnosis-workflow: {message}"
  return if code == 1 then Limits.status message else code

def reportTheory {A : Type} (kind : String) (t : Ground.Theory A) : IO Unit := do
  for (name,goal) in t.claims do
    IO.println s!"  R checked {kind} {name} = {Ground.conclusion (t.atoms.map Prod.fst) goal}"

def imports : List String -> Option (List String)
  | [] => some []
  | "--import" :: file :: more => (imports more).map (fun xs => file :: xs)
  | _ => none

def options (args : List String) : Option (Prod (Option String) (List String)) :=
  match args with
  | "--against" :: review :: more => (imports more).map (fun files => (some review, files))
  | _ => (imports args).map (fun files => (none, files))

def reviewText : Option String -> IO (Option String)
  | some file => return some (<- Limits.read file)
  | none => return none

def withLemmas (args : List String) (act : Library -> List String -> IO UInt32) : IO UInt32 := do
  match <- CommandLine.readLemmas args with
  | .error msg => failWith msg
  | .ok (lib, rest) => act lib rest

end Gnosis.Verifier.Workflow
