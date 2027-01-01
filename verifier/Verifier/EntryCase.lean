import Logic.Certificate.BoundedInput
import Prover.Portable
import Verifier.ReasoningProof
import Prover.Ground
import Language.CliCommand
import Libraries.Arguments
import Language.Interpreter

/-! Required driver executions belong to the reviewed specification.
The argument view fixes initial argByte replies without prescribing a
particular comparison strategy. Other requests use the stream ABI. -/
namespace Gnosis.Verifier.Stream
open Gnosis.Language Gnosis.Language.Tokens
open Gnosis.Libraries.Arguments (View)

structure EntryCase where
  argv : View
  calls : List StreamCall
  status : Int32

namespace EntryCase

def items {A : Type} (one : Parser A) : Parser (List A) := do
  expect "["
  if <- accept "]" then return []
  let mut xs := [<- one]
  while <- accept "," do xs := (<- one) :: xs
  expect "]"
  return xs.reverse

def number (bits : Nat) : Parser Int := do
  let neg <- accept "~"
  let some n := (<- nextToken).toNat? | throw "expected signed integer"
  if n > 2^(bits-1) || (!neg && n == 2^(bits-1)) then throw s!"integer outside i{bits}"
  return if neg then -(Int.ofNat n) else n

def scalar : Ty -> Parser Value
  | .i32 => do return .i32 (.ofInt (<- number 32))
  | .i64 => do return .i64 (.ofInt (<- number 64))
  | _ => throw "unsupported service type"

private def request : Parser StreamCall := do
  let name <- nextToken
  let some op := StreamOp.all.find? (fun op => op.signature.name == name)
    | throw s!"unknown service '{name}'"
  if op == .argByte then throw "argument replies come from the witness argument vector"
  let args <- op.signature.args.mapM scalar
  if op.signature.result == .unit then return .mk op args .unit
  expect "="
  return .mk op args (<- scalar op.signature.result)

-- A successful text request expands to the individual byte calls.
-- A failed write must identify the failed byte explicitly.
def requestGroup : Parser (List StreamCall) := do
  if !(<- accept "streamPutText") then return [<- request]
  let fd <- number 32
  let text <- Gnosis.Language.Cli.literal
  expect "="
  if (<- number 32) != 0 then
    throw "give the failed streamPutByte reply explicitly"
  return text.toUTF8.data.toList.map fun b =>
    StreamCall.mk .putByte [.i32 (.ofInt fd),.i64 (.ofNat b.toNat)] (.i32 0)

def requests : Parser (List StreamCall) := do
  return (<- items requestGroup).flatten

structure Inputs where
  sample : View
  extensible : List Bool

-- Exact words stay fixed. Each marked word can independently acquire
-- any suffix, including the empty suffix, within a valid argument view.
def Inputs.Matches (a : Inputs) (v : View) :=
  v.words.length = a.sample.words.length /\
  forall i : Nat, v.words[i]? = a.sample.words[i]? \/
    a.extensible[i]? = some true /\ exists (w tail : List UInt8),
      a.sample.words[i]? = some w /\ v.words[i]? = some (w ++ tail)

theorem Inputs.matches_sample (a : Inputs) : a.Matches a.sample :=
  .intro rfl (fun _ => .inl rfl)

private def arguments (patterns : Bool) : Parser Inputs := do
  let pairs <- items (do
    if patterns then
      if <- accept "any" then return (true,[])
    let variableWord <- if patterns then accept "prefix" else pure false
    return (variableWord, (<- Gnosis.Language.Cli.literal).toUTF8.data.toList))
  let words := pairs.map Prod.snd
  if words.length + 1 >= 2^31 then throw "argument vector exceeds signed i32"
  if clean : words.all (fun w => !(w.contains 0)) then
    let argv : View := .mk words (by
      intro w hit bad
      have ok := List.all_eq_true.mp clean w hit
      simp at ok
      exact ok bad)
    return .mk argv (pairs.map Prod.fst)
  else throw "NUL in argument"

def parse : Parser EntryCase := do
  let argv := (<- arguments false).sample
  let cs <- requests
  expect "returns"
  return .mk argv cs (.ofInt (<- number 32))

/-- One statement for every vector matching a listed pattern. The schedule
is a service assumption. A proof must supply all vectors when using it. -/
structure Family where
  inputs : List Inputs
  nonempty : inputs.isEmpty = false
  calls : List StreamCall
  status : Int32

def Family.atInput (f : Family) (v : View) : EntryCase := .mk v f.calls f.status

open Gnosis.Prover.Reasoning

abbrev Theory := Ground.Theory Family

private def segment (defs : List (Prod String (List StreamCall))) : Parser (List StreamCall) := do
  if (<- peek) == "[" then return <- requests
  let x <- identifier
  let some cs := defs.lookup x | throw s!"unknown call sequence '{x}'"
  return cs

private def sequence (defs : List (Prod String (List StreamCall))) : Parser (List StreamCall) := do
  let mut cs <- segment defs
  while <- accept "+" do
    expect "+"
    cs := cs ++ (<- segment defs)
  return cs

def statements : Parser Theory := do
  if !(<- accept "executions") then return .mk [] []
  let mut defs := []
  let mut atoms : List (Prod String Family) := []
  let mut names := []
  while <- accept "def" do
    let name <- ReasoningProof.ident
    if names.contains name then throw s!"duplicate definition '{name}'"
    names := name :: names
    expect "="
    if <- accept "runs" then
      let vs <- items (arguments true)
      if nonempty : vs.isEmpty = false then
        let cs <- sequence defs
        expect "returns"
        atoms := (name, .mk vs nonempty cs (.ofInt (<- number 32))) :: atoms
      else throw "empty execution domain"
    else
      defs := (name, <- sequence defs) :: defs
  if atoms.isEmpty then throw "expected an execution family"
  let ordered := atoms.reverse
  let goals <- declarations "ensures" (do
    let key <- identifier
    expect ":"
    return (key, <- ReasoningProof.formula (ordered.map Prod.fst)))
  expect "end"
  let t : Theory := .mk ordered goals
  if !t.positiveClaim then throw "expected a positive execution claim"
  if !(goals.map Prod.fst).Nodup then throw "duplicate execution claim"
  return t

/-- The enclosing specification supplies the goal and the oracle
reestablishes its selected premises. Never read a goal from the tree. -/
private def proofBody (symbols : List String) : Parser Term := do
  if let "replay" :: quoted :: tail := <- get then
    if quoted.startsWith "\"" then
      set tail
      let text := ((quoted.drop 1).dropEnd 1).toString
      if let .error msg := Logic.Certificate.Input.checkBudget text then throw msg
      let some tokens := Logic.Reasoning.Higher.Wire.readTokens text
        | throw "malformed R certificate tokens"
      let some (.pair (.num 0) (.pair (.num 0) raw)) := Logic.Reasoning.Higher.Wire.decode tokens
        | throw "expected a direct R certificate"
      return .certificate raw
  ReasoningProof.term symbols

def proofSection (symbols : List String) (sectionName : String := "executions") : Parser Ground.Outline := do
  if symbols.isEmpty then return .mk [] (.mk [] [])
  expect sectionName
  let helpers <- ReasoningProof.helpers
  expect "establish"
  let selected <- items identifier
  let terms <- declarations "show" (do
    let key <- identifier
    expect "by"
    return (key, <- proofBody symbols))
  expect "end"
  return .mk selected (.mk helpers terms)

end EntryCase
end Gnosis.Verifier.Stream
