import Compiler.Replay
import Verifier.FilePacket
import Verifier.FileBehavior
import Verifier.CliPolicy
import Verifier.RegistryLifetime

/-! Replay the execution section against the independently supplied
file. Coverage includes every word suffix admitted by a prefix or any
pattern. A guessed reply at an unspecified byte is never evidence. -/
namespace Gnosis.Verifier.FileProof.Streams
open Gnosis.Language Gnosis.Compiler.Machine Gnosis.Prover.Reasoning
open Gnosis.Verifier.Stream
open EntryCase (Inputs Family)

def entry := "gnosis_main"

/-- Select only the executions block at the grammar-defined position.
Other application contracts have separate meanings and are excluded. -/
def specification (spec : String) : Except String EntryCase.Theory := do
  let (_,ts) <- Tokens.splitHeader spec
  let (t,rest) <- (do
    discard Cli.Grammar.contract
    EntryCase.statements).run ts
  if t.claims.isEmpty then throw "expected executions after namespace, imports and optional cli"
  if rest.contains "executions" then throw "multiple executions sections"
  return t

def Fact (ir : String) (f : Family) :=
  Schedule.Restored f.calls /\
  forall a, List.Mem a f.inputs -> forall v, a.Matches v ->
    Schedule.Legal v.words.length f.calls /\ File.Realizes ir entry (f.atInput v)

def Row (ir : String) (f : Family) (a : Inputs) (xs : Tape) :=
  Schedule.Restored f.calls /\ Schedule.Legal a.sample.words.length f.calls /\
  exists reads, (forall v, a.Matches v -> Statement.Argv.Checks v reads) /\
    xs = events (reads ++ f.calls) /\
    File.Included ir entry a.sample.words.length xs (.w32 f.status.toBitVec)

inductive Rows (ir : String) (f : Family) : List Inputs -> List Tape -> Prop where
  | nil : Rows ir f [] []
  | cons {a xs as runs} : Row ir f a xs -> Rows ir f as runs -> Rows ir f (a :: as) (xs :: runs)

abbrev Valid (ir : String) (f : Family) := Rows ir f f.inputs

variable {ir spec cert : String} {m : IR.Module} {f : Family} {ts : List Tape}

theorem fact (ok : Valid ir f ts) : Fact ir f := by
  have member : forall a, List.Mem a f.inputs -> exists xs, Row ir f a xs := by
    have all {as : List Inputs} {runs} (h : Rows ir f as runs) :
        forall a, List.Mem a as -> exists xs, Row ir f a xs := by
      induction h with
      | nil => exact fun _ hit => nomatch hit
      | cons row _ ih =>
        intro a hit
        cases hit with
        | head => exact .intro _ row
        | tail _ h => exact ih _ h
    exact all ok
  constructor
  . have ne := f.nonempty
    cases eq : f.inputs with
    | nil => rw [eq] at ne; contradiction
    | cons a as =>
      let .intro _ row := member a (by rw [eq]; exact .head _)
      exact row.1
  . intro a hit v matchesView
    let .intro xs (.intro _ (.intro legal (.intro reads (.intro checks (.intro eq run))))) :=
      member a hit
    refine .intro (by rw [matchesView.1]; exact legal) (.intro reads (.intro (checks v matchesView) ?_))
    change File.Included _ _ v.words.length (events (reads ++ f.calls)) (.w32 f.status.toBitVec)
    rw [matchesView.1,<- eq]
    exact run

/-- Read argument coordinates only. The final tape comparison checks
each symbol, width, coordinate and answer against the specification. -/
private def coordinates (a : Inputs) : Tape ->
    Except String {reads : Calls // forall v, a.Matches v -> Statement.Argv.Checks v reads}
  | [] => .ok (.mk [] (fun _ _ _ h => nomatch h))
  | .mk _ [.w32 i,.w64 k] _ :: xs => do
    let j := Int32.ofBitVec i
    let offset := Int64.ofBitVec k
    if known : a.known j.toInt offset.toInt then
      let .mk reads ok <- coordinates a xs
      return .mk (Statement.Argv.read a.sample j offset :: reads) (by
        intro v matchView e hit
        cases hit with
        | head => exact Inputs.valid matchView known
        | tail _ h => exact ok v matchView e h)
    throw "argument read depends on unspecified bytes"
  | _ => .error "malformed argument read"

/-- Check each request before supplying its reply. Keep budget exhaustion
distinct from a wrong or incomplete tape, even with pending calls. -/
def consume (w : Word) (t : Trace Word) (xs : Tape) :
    Except String (PLift (Plays t xs w [])) :=
  match t,xs with
  | .timeout,_ => .error "IR execution fuel exhausted"
  | .done x,[] => do
    if ok : x = w then return .up (by rw [ok]; exact .done)
    throw "wrong return status"
  | .ask sym args k,.mk name values value :: tail => do
    if ok : name = sym /\ values = args then
      let .up rest <- consume w (k value) tail
      return .up (by rw [ok.1,ok.2]; exact .ask rest)
    throw s!"wrong call at '{sym}'"
  | _,_ => .error "IR fault or wrong tape length"

def checkRow (dec : IR.decode ir = some m) (fuel : Nat) (f : Family) (a : Inputs) (xs : Tape) :
    Except String (PLift (Row ir f a xs)) := do
  let .mk reads valid <- coordinates a (xs.take (xs.length - f.calls.length))
  if eq : xs = events (reads ++ f.calls) then
    let n := a.sample.words.length
    let .up legal <- Schedule.checkRestored n f.calls
    let tr := IR.execute m entry [.w32 (Int32.ofNat n).toBitVec] fuel
    let .up run <- consume (.w32 f.status.toBitVec) tr xs
    return .up (.intro legal.2 (.intro legal.1 (.intro reads (.intro valid
      (.intro eq (File.includedOfReplay (argc := n) dec run.full))))))
  throw "tape disagrees with the argument view or declared calls"

private def checkRows (dec : IR.decode ir = some m) (fuel : Nat) (f : Family) :
    (as : List Inputs) -> (runs : List Tape) -> Except String (PLift (Rows ir f as runs))
  | [],[] => .ok (.up .nil)
  | a :: as,x :: xs => do
    let .up row <- checkRow dec fuel f a x
    let .up rest <- checkRows dec fuel f as xs
    return .up (.cons row rest)
  | _,_ => .error "expected exactly one run per input pattern"

structure Checked (spec ir cert : String) where
  theory : EntryCase.Theory
  module : IR.Module
  packet : Packet
  expected : specification spec = .ok theory
  decoded : IR.decode ir = some module
  signature : Entry module entry .i32
  supplied : parsePacket "executions" cert = .ok packet
  evidence : Ground.Receipt theory (Valid ir) packet

theorem Checked.guarantee (c : Checked spec ir cert) :
    specification spec = .ok c.theory /\ IR.decode ir = some c.module /\
    Entry c.module entry .i32 /\ parsePacket "executions" cert = .ok c.packet /\
    Ground.Supported (c.theory.meaning (Fact ir)) c.theory.claims /\
    exists e, List.Mem e c.theory.atoms /\ Fact ir e.2 :=
  .intro c.expected (.intro c.decoded (.intro c.signature (.intro c.supplied
    (c.evidence.sound (fun _ _ h => fact h)))))

def check (spec ir cert : String) (fuel : Nat) : Except String (Checked spec ir cert) := do
  match expected : specification spec, supplied : parsePacket "executions" cert with
  | .error msg,_ | _,.error msg => throw msg
  | .ok t,.ok pkt =>
    match dec : IR.decode ir with
    | none => throw "invalid stream IR"
    | some m =>
      let .up sig <- checkEntry m entry .i32
      let checked <- Ground.checkPacket t (rel := Valid ir) (fun f => checkRows dec fuel f f.inputs) pkt
      return .mk t m pkt expected dec sig supplied checked

end Gnosis.Verifier.FileProof.Streams
