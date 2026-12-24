import Lucifer.Certificate.Format
import Lucifer.FirstOrder.Certificate.Format

open Lucifer.Certificate

private def usage : String :=
  "usage: lucifer-check [--first-order] EXPECTED.json CERTIFICATE.json"

private def checkFiles {S : Type} (readClaim : String -> Except String S)
    (check : String -> S -> Bool) (claimFile certificateFile : String) : IO UInt32 := do
  try
    let claimText <- IO.FS.readFile claimFile
    match readClaim claimText with
    | .error message =>
      IO.eprintln s!"invalid expected sequent: {message}"
      return 2
    | .ok expected =>
      let source <- IO.FS.readFile certificateFile
      if check source expected then
        IO.println "accepted"
        return 0
      else
        IO.eprintln "rejected"
        return 1
  catch e =>
    IO.eprintln s!"input error: {e}"
    return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] =>
    IO.println usage
    return 0
  | [claimFile, certificateFile] =>
    checkFiles (readAscii (a := Sequent)) checkText claimFile certificateFile
  | ["--first-order", claimFile, certificateFile] =>
    checkFiles Lucifer.FirstOrder.Certificate.readClaim
      Lucifer.FirstOrder.Certificate.checkText claimFile certificateFile
  | _ =>
    IO.eprintln usage
    return 2
