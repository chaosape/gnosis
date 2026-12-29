import Verifier.StreamTransfer

/-! A stream-copy contract and proof witnesses for finite environmental
choices. The expected bytes and exit code depend only on the specification. -/
namespace Gnosis.Verifier.Stream

open Gnosis.Language

inductive SourceKind where
  | stdin | file | missing | readError | closeError
  deriving DecidableEq

structure Input where
  kind : SourceKind
  bytes : Bytes

inductive Fault where
  | none | allocation | write (accepted : Nat) | zero (accepted : Nat)
  deriving DecidableEq

structure Scenario where
  name : String
  inputs : List Input
  fault : Fault

def Scenario.count (s : Scenario) : Int32 :=
  if s.inputs.head?.map Input.kind == some .stdin then 0 else Int32.ofNat s.inputs.length

def Scenario.data (s : Scenario) := s.inputs.flatMap Input.bytes

def Scenario.expected (s : Scenario) : Bytes :=
  match s.fault with
  | .allocation => []
  | .write n | .zero n => s.data.take n
  | .none => s.data

def Scenario.exit (s : Scenario) : Int32 :=
  if s.fault == .none && s.inputs.all (fun i => i.kind == .file || i.kind == .stdin)
  then 0 else 1

/-- A partition of one nonempty read into write replies. The final
reply may be a zero or an error for a corresponding failure claim. -/
structure Chunk where
  size : Nat
  replies : List Int64

structure Cursor (cap : Nat) where
  ledger : Ledger cap
  chunks : List Chunk
  stopped : Bool := false

variable {cap : Nat}

private def drain (s : Scenario) (c : Cursor cap) (n : Nat) (replies : List Int64) :
    Except String (Cursor cap) := do
  let mut current := c
  for r in replies do
    if current.stopped then throw "write after output failure"
    let l := current.ledger
    let sent <- l.send (n - l.state.pending.length) r
    if r <= 0 then
      let failed := if r == 0 then Fault.zero sent.state.accepted.length
        else Fault.write sent.state.accepted.length
      if failed != s.fault then throw "unexpected write failure or wrong accepted prefix"
      current := {current with ledger := sent.note (.report 0), stopped := true}
    else
      current := {current with ledger := sent}
  if !current.stopped && !current.ledger.state.pending.isEmpty then
    throw "unsent bytes at end of write partition"
  return current

private def copyInput (s : Scenario) (input : Input) (index : Int32)
    (c : Cursor cap) : Except String (Cursor cap) := do
  let fd : Int32 := if input.kind == .stdin then 0 else 3
  if input.kind == .missing then
    return { c with ledger := (c.ledger.note (.openInput index (-1))).note (.report index) }
  let mut cur := c
  if fd != 0 then cur := {cur with ledger := cur.ledger.note (.openInput index fd)}
  let mut rest := input.bytes
  for chunk in c.chunks do
    if cur.stopped || rest.isEmpty then break
    if chunk.size == 0 || chunk.size > cap || chunk.size > rest.length then
      throw "invalid read partition"
    let l <- cur.ledger.receive fd (rest.take chunk.size)
    rest := rest.drop chunk.size
    cur <- drain s {cur with ledger := l, chunks := cur.chunks.tail} chunk.size chunk.replies
  let mut l := cur.ledger
  if !cur.stopped then
    if !rest.isEmpty then throw "missing read partition"
    if input.kind == .readError then
      l := (l.note (.emptyRead fd (Int64.ofNat cap) (-1) (by decide))).note (.report index)
    else
      l := l.note (.emptyRead fd (Int64.ofNat cap) 0 (by decide))
  if fd != 0 then
    if input.kind == .closeError then
      l := (l.note (.close fd (-1))).note (.report index)
    else
      l := l.note (.close fd 0)
  return { cur with ledger := l }

def schedule (capacity : Nat) (s : Scenario) (chunks : List Chunk) :
    Except String (Ledger capacity) := do
  if s.fault == .allocation then
    if !chunks.isEmpty then throw "data after failed allocation"
    return ((Ledger.start capacity).note (.noMemory (Int64.ofNat capacity))).note (.report 0)
  let mut c : Cursor capacity := { ledger := Ledger.allocate capacity, chunks }
  let mut index : Int32 := if s.count == 0 then 0 else 1
  for input in s.inputs do
    if c.stopped then break
    c <- copyInput s input index c
    index := index + 1
  if !c.chunks.isEmpty then throw "unused read evidence"
  if !c.stopped && s.fault != .none then throw "missing specified output failure"
  c.ledger.release

/-- Close the ledger only if every external call was made with the
specified operands, no other service was used, and the program returned
the audited status. The script contains no allowed legacy events. -/
def conforms (program : Program) (s : Scenario) (st : State) : Bool :=
  let (outcome, runtime) := executeWithFuel program [.i32 s.count] {} defaultFuel st.calls
  match outcome with
  | .returned (.i32 code) =>
    code == s.exit && runtime.remainingCalls.isEmpty && runtime.history.events.isEmpty
  | _ => false

structure Checked (program : Program) (cap : Nat) (s : Scenario) (chunks : List Chunk) where
  ledger : Ledger cap
  scheduleMatches : schedule cap s chunks = .ok ledger
  run : conforms program s ledger.state = true
  exactBytes : ledger.state.accepted = s.expected
  released : ledger.state.heap = [] \/ ledger.state.heap = [none]

def checkCase (program : Program) (capacity : Nat) (s : Scenario) (chunks : List Chunk) :
    Except String (Checked program capacity s chunks) := do
  match scheduleMatches : schedule capacity s chunks with
  | .error msg => throw msg
  | .ok l =>
    if run : conforms program s l.state = true then
      if out : l.state.accepted = s.expected then
        if clear : l.state.heap = [] \/ l.state.heap = [none] then
          return {ledger := l, scheduleMatches, run, exactBytes := out, released := clear}
        else throw "live allocation at return"
      else throw "output disagrees with contract"
    else throw "typed program did not replay the exact stream calls and exit status"

theorem Checked.accounting {program s chunks} (ok : Checked program cap s chunks) :
    s.expected ++ ok.ledger.state.pending = ok.ledger.state.received := by
  rw [<- ok.exactBytes]
  exact ok.ledger.valid.balance

theorem Checked.execution {program s chunks} (ok : Checked program cap s chunks) :
    let result := executeWithFuel program [.i32 s.count] {} defaultFuel ok.ledger.state.calls
    result.1 = .returned (.i32 s.exit) /\ result.2.remainingCalls = [] /\
      result.2.history.events = [] := by
  have correct := ok.run
  unfold conforms at correct
  dsimp only
  cases eq : executeWithFuel program [.i32 s.count] {} defaultFuel ok.ledger.state.calls with
  | mk outcome runtime =>
    rw [eq] at correct
    cases outcome with
    | failed => cases correct
    | returned v =>
      cases v <;> simp_all [and_assoc]

end Gnosis.Verifier.Stream
