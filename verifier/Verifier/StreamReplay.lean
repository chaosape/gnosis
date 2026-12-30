import Verifier.StreamContract
import Language.Source

namespace Gnosis.Verifier.Stream.Replay

open Gnosis.Language
open Gnosis.Language.Tokens

structure Specification where
  name : String
  capacity : Nat
  cases : List Scenario

private def natural (limit : Nat) : Parser Nat := do
  let token <- nextToken
  let some n := token.toNat? | throw s!"expected a natural number, got '{token}'"
  if n > limit then throw s!"{token} exceeds {limit}"
  return n

private def bracketed {A : Type} (item : Parser A) : Parser (List A) := do
  expect "["
  if <- accept "]" then return []
  let mut items := [<- item]
  while <- accept "," do
    items := (<- item) :: items
  expect "]"
  return items.reverse

private def parseInput : Parser Input := do
  let kind <- match <- nextToken with
    | "stdin" => pure SourceKind.stdin
    | "file" => pure .file
    | "missing" => return {kind := .missing, bytes := []}
    | "readError" => pure .readError
    | "closeError" => pure .closeError
    | token => throw s!"invalid input '{token}'"
  let bytes <- bracketed (do return UInt8.ofNat (<- natural 255))
  return {kind, bytes}

private def scenario : Parser Scenario := do
  let name <- identifier
  expect "="
  let inputs <- bracketed parseInput
  if inputs.isEmpty || inputs.length > 2147483646 then throw "invalid input count"
  if inputs.length > 1 && inputs.any (fun i => i.kind == .stdin) then
    throw "stdin must be the sole input"
  let mut fault := Fault.none
  if <- accept "with" then
    fault <- match <- nextToken with
      | "allocError" => pure .allocation
      | "writeError" => Fault.write <$> natural 9223372036854775807
      | "zeroWrite" => Fault.zero <$> natural 9223372036854775807
      | token => throw s!"unknown failure '{token}'"
  return {name, inputs, fault}

def specification : Parser Specification := do
  expect "scenarios"
  let name <- identifier
  expect "capacity"
  -- Keep the bounded replay heap small. This is a checker resource limit.
  let capacity <- natural 1048576
  if capacity == 0 then throw "zero buffer capacity"
  let mut cases : List Scenario := []
  while <- accept "case" do
    let item <- scenario
    if cases.any (fun prev => prev.name == item.name) then
      throw s!"duplicate case '{item.name}'"
    cases := item :: cases
  if cases.isEmpty then throw "no claims to check"
  return {name, capacity, cases := cases.reverse}

private def chunk : Parser Chunk := do
  expect "read"
  let size <- natural 1048576
  let replies <- bracketed (do
    if <- accept "error" then return (-1 : Int64)
    return Int64.ofNat (<- natural 9223372036854775807))
  return {size, replies}

private def evidence (spec : Specification) : Parser (List (List Chunk)) := do
  expect "replies"
  expect spec.name
  let mut items := []
  for claim in spec.cases do
    expect "case"
    expect claim.name
    expect "="
    items := (<- bracketed chunk) :: items
  return items.reverse

/-- The result retains a proof for every claim in the audited list.
A missing or surplus witness cannot be hidden by truncating a zip. -/
inductive CheckedAll (p : Program) (cap : Nat) : List Scenario -> List (List Chunk) -> Type
  | nil : CheckedAll p cap [] []
  | cons {s ss rest chunks} (head : Checked p cap s chunks) (tail : CheckedAll p cap ss rest) :
      CheckedAll p cap (s :: ss) (chunks :: rest)

private def checkAll (p : Program) (cap : Nat) :
    (claims : List Scenario) -> (proofs : List (List Chunk)) ->
      Except String (CheckedAll p cap claims proofs)
  | [], [] => .ok .nil
  | s :: ss, chunks :: rest => do
    match checkCase p cap s chunks with
    | .error msg => throw s!"case {s.name} failed: {msg}"
    | .ok head => return .cons head (<- checkAll p cap ss rest)
  | _, _ => .error "claim and proof counts differ"

def entryMatches (p : Program) : Bool :=
  match p.functions with
  | [fn] => p.entry == "gnosis_main" && fn.name == p.entry &&
    fn.params.map Prod.snd == [.i32] && fn.result == .i32
  | _ => false

structure Result (implementation contract replies : String) where
  program : Program
  spec : Specification
  witnesses : List (List Chunk)
  sourceMatches : Source.parseProgram implementation = .ok program
  specMatches : parseAll specification contract = .ok spec
  repliesMatch : parseAll (evidence spec) replies = .ok witnesses
  typed : checkProgram program = .ok ()
  entry : entryMatches program = true
  checked : CheckedAll program spec.capacity spec.cases witnesses

private def parsed {A : Type} (value : Except String A) :
    Except String { x : A // value = .ok x } :=
  match value with
  | .error msg => .error msg
  | .ok x => .ok (.mk x rfl)

/-- The same finite tests can run on an already linked program. -/
structure Batch (program : Program) (contract replies : String) where
  spec : Specification
  witnesses : List (List Chunk)
  specMatches : parseAll specification contract = .ok spec
  repliesMatch : parseAll (evidence spec) replies = .ok witnesses
  typed : checkProgram program = .ok ()
  checked : CheckedAll program spec.capacity spec.cases witnesses

def checkBatch (program : Program) (contract replies : String) :
    Except String (Batch program contract replies) := do
  let .mk spec specMatches <- parsed (parseAll specification contract)
  let .mk witnesses repliesMatch <- parsed (parseAll (evidence spec) replies)
  let .mk _ typed <- parsed (checkProgram program)
  let checked <- checkAll program spec.capacity spec.cases witnesses
  return .mk spec witnesses specMatches repliesMatch typed checked

def verify (implementation contract replies : String) :
    Except String (Result implementation contract replies) := do
  let .mk program sourceMatches <- parsed (Source.parseProgram implementation)
  if entry : entryMatches program = true then
    let b <- checkBatch program contract replies
    return .mk program b.spec b.witnesses sourceMatches b.specMatches b.repliesMatch b.typed entry b.checked
  else throw "stream binding requires one gnosis_main : i32 -> i32"

theorem CheckedAll.member {program cap cases witnesses} (all : CheckedAll program cap cases witnesses)
    (s : Scenario) (mem : List.Mem s cases) :
    exists chunks, List.Mem chunks witnesses /\ Nonempty (Checked program cap s chunks) := by
  induction all with
  | nil => cases mem
  | cons head _ ih =>
    cases mem with
    | head => exact .intro _ (.intro (.head _) (.intro head))
    | tail _ rest =>
      let .intro chunks (.intro found ok) := ih rest
      exact .intro chunks (.intro (.tail _ found) ok)

/-- Soundness is relative to the specified finite scenarios and the
submitted partitions. No statement about native execution is used. -/
theorem Result.replay {impl spec replies} (r : Result impl spec replies)
    (s : Scenario) (mem : List.Mem s r.spec.cases) :
    Source.parseProgram impl = .ok r.program /\ checkProgram r.program = .ok () /\
    exists chunks state, List.Mem chunks r.witnesses /\
      Transfer r.spec.capacity state /\
      state.accepted = s.expected /\ state.accepted ++ state.pending = state.received /\
      (state.heap = [] \/ state.heap = [none]) /\
      (let run := executeWithFuel r.program [.i32 s.count] {} defaultFuel state.calls
       run.1 = .returned (.i32 s.exit) /\ run.2.remainingCalls = [] /\
       run.2.history.events = []) := by
  let .intro chunks (.intro found (.intro ok)) := r.checked.member s mem
  exact .intro r.sourceMatches (.intro r.typed (.intro chunks (.intro ok.ledger.state
    (.intro found (.intro ok.ledger.valid (.intro ok.exactBytes (.intro ok.ledger.valid.balance
      (.intro ok.released ok.execution))))))))

end Gnosis.Verifier.Stream.Replay
