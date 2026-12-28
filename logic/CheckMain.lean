import Logic.Reasoning.Higher.Format
import Logic.Certificate.Format
import Logic.FirstOrder.Certificate.Format

open Logic.Certificate

private def usage : String :=
  "usage: logic-check [--first-order] EXPECTED.json CERTIFICATE.json\nusage: logic-check --reasoning EXPECTED.txt CERTIFICATE.txt"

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
  | ["--reasoning", claimFile, certificateFile] =>
    checkFiles Logic.Reasoning.Higher.Wire.readExpected
      Logic.Reasoning.Higher.Wire.checkText claimFile certificateFile
  | ["--first-order", claimFile, certificateFile] =>
    checkFiles Logic.FirstOrder.Certificate.readClaim
      Logic.FirstOrder.Certificate.checkText claimFile certificateFile
  | _ =>
    IO.eprintln usage
    return 2
