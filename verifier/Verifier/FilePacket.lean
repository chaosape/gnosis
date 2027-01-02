import Prover.Premises
import Verifier.EntryCase
import Verifier.Limits
import Compiler.IRExecution

/-! A file certificate carries the actual interaction for each selected
case, followed by R certificates. The expected formulas are external. -/
namespace Gnosis.Verifier.FileProof
open Gnosis.Prover.Reasoning Gnosis.Compiler.Machine
open Gnosis.Language.Tokens Stream.EntryCase

abbrev Tape := List Event
abbrev Packet := Ground.Packet (List Tape)

-- Check decimal length before the shared signed conversion. The sign
-- is a separate token and the minimum signed i64 has 19 digits.
private def integer (width : Nat) : Parser Int := do
  let ts <- get
  let rest := if ts.head? == some "~" then ts.tail else ts
  if (rest.headD "").utf8ByteSize > (if width == 32 then 10 else 19) then
    throw "ABI decimal limit exceeded"
  number width

private def word : Parser Word := do
  match <- nextToken with
  | "i32" => return .w32 (.ofInt 32 (<- integer 32))
  | "i64" => return .w64 (.ofInt 64 (<- integer 64))
  | "unit" => return .void
  | tok => throw s!"unknown word width '{tok}'"

private def record : Parser Event := do
  let sym <- identifier
  let args <- items word
  expect "="
  return .mk sym args (<- word)

private def delivery : Parser (Prod String (List Tape)) := do
  let key <- identifier
  let runs <- items (items record)
  if runs.any (fun r => r.length > Limits.depth) then throw "ABI event limit exceeded"
  return (key,runs)

def readTree : Parser (List Nat) := do
  let quoted <- nextToken
  if !quoted.startsWith "\"" then throw "expected a quoted R tree"
  let text := ((quoted.drop 1).dropEnd 1).toString
  if let .error msg := Logic.Certificate.Input.checkBudget text then throw msg
  let some tokens := Logic.Reasoning.Higher.Wire.readTokens text | throw "malformed R tree"
  return tokens

def readGoals : Parser (List (Prod String (List Nat))) :=
  declarations "show" (do
    let key <- identifier
    expectWords "by replay"
    return (key,<- readTree))

def parsePacket (mode : String) := parseAll (do
  expect "file"
  expect mode
  let rows <- declarations "premise" delivery
  let goals <- readGoals
  expect "end"
  return (Ground.Packet.mk rows goals : Packet))

def Entry (m : IR.Module) (name : String) (ty : Gnosis.Language.Ty) :=
  exists fn, IR.lookup m name = some fn /\ fn.result = ty /\ fn.args = [ty]

def checkEntry (m : IR.Module) (name : String) (ty : Gnosis.Language.Ty) :
    Except String (PLift (Entry m name ty)) := do
  match ok : IR.lookup m name with
  | some f =>
    if shape : f.result = ty /\ f.args = [ty] then return .up (.intro f (.intro ok shape))
    throw s!"wrong entry type for '{name}'"
  | none => throw s!"missing entry '{name}'"

end Gnosis.Verifier.FileProof
