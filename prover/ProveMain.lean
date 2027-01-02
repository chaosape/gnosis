import Prover.Session

/-! One goal per session. The interactive shell and batch driver share
the same replay and export checks. Keep the expected claim separate. -/
open Prover
open Logic.Certificate.Input

private def usage := "usage: gnosis-prove [--lemma NAME CERT]... SPEC [PROOF [CERT]] | --claim SPEC CLAIM | --open r|sl CLAIM"

private def getResult {A : Type} (r : Result A) : IO A :=
  match r with
  | .ok a => pure a
  | .error msg => throw (IO.userError msg)

private def fresh (file data : String) : IO Unit := do
  IO.FS.withFile file .writeNew fun h => h.putStr data

private def shell (initial : Session) : IO UInt32 := do
  let mut s := initial
  let input <- IO.getStdin
  IO.println s.current.view
  repeat
    let line := (<- input.getLine)
    if line.isEmpty then break
    let text := line.trimAscii.toString
    try
      match <- getResult (command text) with
      | [.atom "quit"] => break
      | [.atom "save",.atom file] => fresh file s.script
      | [.atom "load",.atom file] =>
        s <- getResult ((session s.expected s.library).replay (<- readBounded file false))
      | [.atom "export",.atom file] => fresh file (<- getResult s.evidence)
      | _ => s <- getResult (s.next text)
    catch e => IO.eprintln e
    IO.println s.current.view
  return if s.current.names.isEmpty then 0 else 1

private def inputs (lib : Evidence) : List String -> IO (Prod Evidence (List String))
  | "--lemma" :: name :: file :: rest => do
    if (lib.lookup name).isSome then throw (IO.userError s!"duplicate certificate name {name}")
    inputs ((name,<- readBounded file true) :: lib) rest
  | args => return (lib,args)

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then IO.println usage; return 0
  try
    let (lib,args) <- inputs [] args
    match args with
    | ["--claim",spec,out] =>
      let g <- getResult (parseGoal (<- readBounded spec false))
      fresh out g.text
    | ["--open",level,file] =>
      return <- shell (session (<- getResult (readClaim level (<- readBounded file true))) lib)
    | [spec] => return <- shell (session (<- getResult (parseGoal (<- readBounded spec false))) lib)
    | [spec,proof] | [spec,proof,_] =>
      let g <- getResult (parseGoal (<- readBounded spec false))
      let s <- getResult ((session g lib).replay (<- readBounded proof false))
      let evidence <- getResult s.evidence
      if let some out := args[2]? then fresh out evidence
      IO.println "accepted"
    | _ =>
      IO.eprintln usage
      return 2
    return 0
  catch e =>
    IO.eprintln s!"gnosis-prove: {e}"
    return 1
