import Verifier.RegistryLifetime
import Prover.GroundPair
import Compiler.Replay
import Verifier.CliPolicy
import Verifier.ArgumentEffects
import Verifier.MachineAgreement
import Verifier.StatementCoverage

/-! Witness a reviewed execution of the actual program entry. This
obligation is independent of any loop proof or application algorithm.
Only initial argument reads are implicit. Every remaining service call,
reply and the final status must match the specification exactly. -/
namespace Gnosis.Verifier.Stream.EntryCase
open Gnosis.Language Gnosis.Compiler.Machine
open Gnosis.Libraries.Arguments (View)

def count (row : EntryCase) := Int32.ofNat row.argv.words.length
def args (row : EntryCase) : List Value := [.i32 row.count]

open Gnosis.Libraries

-- Unspecified suffixes can change an end-of-string reply. A read
-- beyond the specified bytes of an extensible word has no fixed value.
def Inputs.known (a : Inputs) (i k : Int) :=
  (i < 1 || k < 0) || a.extensible[i.toNat - 1]? != some true ||
    (Arguments.get a.sample i k).isSome

theorem Inputs.agree {a : Inputs} {v : View} {i k : Int} (covers : a.Matches v)
    (known : a.known i k = true) : Arguments.get a.sample i k = Arguments.get v i k := by
  by_cases bad : i < 1 \/ k < 0
  . simp [Arguments.get, bad]
  have ok : (i < 1 || k < 0) = false := by simp; omega
  cases covers.2 (i.toNat - 1) with
  | inl fixed => simp [Arguments.get, ok, fixed]
  | inr loose =>
    let .intro mark (.intro w (.intro tail (.intro sample actual))) := loose
    simp [Inputs.known, ok, mark, Arguments.get, sample] at known
    simp [Arguments.get, ok, sample, actual, List.getElem?_append_left known]

theorem Inputs.valid {a : Inputs} {v : View} (covers : a.Matches v)
    {i : Int32} {k : Int64} (known : a.known i.toInt k.toInt = true) :
    Statement.Argv.Valid v (Statement.Argv.read a.sample i k) := by
  refine .intro i (.intro k ?_)
  unfold Statement.Argv.read Statement.Argv.value Gnosis.Libraries.Arguments.result
  rw [agree covers known]

-- The target only suggests the initial argument reads. Each reply
-- comes from the reviewed view. Source replay checks the entire script.
private def probes (a : Inputs) : Nat -> Trace Word ->
    Except String {cs : Calls // forall v, a.Matches v -> Statement.Argv.Checks v cs}
  | 0, _ => .error "argument probe budget exhausted"
  | n+1, .ask symbol [.w32 i, .w64 k] next => do
    if symbol == StreamOp.argByte.signature.symbol then
      let j := Int32.ofBitVec i
      let offset := Int64.ofBitVec k
      if known : a.known j.toInt offset.toInt then
        let e := Statement.Argv.read a.sample j offset
        let .mk rest valid <- probes a n (next (Word.encode e.result))
        return .mk (e :: rest) (by
          intro v matchesInput x hit
          cases hit with
          | head => exact Inputs.valid matchesInput known
          | tail _ h => exact valid v matchesInput x h)
      throw s!"unspecified byte {offset} of argument {j}"
    return .mk [] (fun _ _ _ h => nomatch h)
  | _, _ => .ok (.mk [] (fun _ _ _ h => nomatch h))

variable {p : Program} {row : EntryCase} {cs : Calls} {fuel : Nat}

def Exact (p : Program) (row : EntryCase) (script : Calls) :=
    let result := Value.i32 row.status
    let n := row.argv.words.length
    Statement.Returns p row.args script result [] /\
    exists bound, forall f, bound <= f ->
      executeWithFuel p row.args {} f script = (.returned result, {}) /\
      (Lowering.start p n f).follow (events script) = some (.done (Word.encode result)) /\
      (Lowering.blockStart p n f).follow (events script) = some (.done (Word.encode result))

def Realized (p : Program) (row : EntryCase) :=
  exists reads, Statement.Argv.Checks row.argv reads /\ Exact p row (reads ++ row.calls)

theorem exactScript {s : RuntimeState} {name : String} {body : Stmt}
    (typed : checkProgram p = .ok ())
    (entry : lookupFunction p p.entry = some (.mk p.entry [(name,.i32)] .i32 body))
    (scope : Statement.Supported body)
    (executed : executeWithFuel p row.args {} fuel (cs ++ row.calls) = (.returned (.i32 row.status), s))
    (consumed : s.remainingCalls = []) :
    Exact p row (cs ++ row.calls) := by
  let full := cs ++ row.calls
  let result := Value.i32 row.status
  have deriv := (Statement.complete scope
    ((Statement.application (args := row.args) entry rfl result fuel full s).mp executed)).1
  rw [consumed] at deriv
  have hit : Statement.Returns p row.args full result [] :=
    .intro _ (.intro entry (.intro rfl (Statement.bounded.mpr (.intro fuel deriv))))
  have run := (Statement.application (args := row.args) entry rfl result fuel full {}).mpr
    ((Statement.atFuel scope p fuel).mp deriv)
  have all := (Statement.entry_iff p row.args (by
    intro f h
    rw [entry] at h
    cases h
    exact scope) full result []).mp hit
  let .intro n later := all
  have machine := Lowering.supportedWordExecution (count := row.count) typed entry scope run
  refine .intro hit (.intro (max n (max fuel (Blocks.cost fuel))) ?_)
  intro f large
  let bounds := Nat.max_le.mp large
  refine .intro (later f bounds.1) (.intro ?_ ?_)
  . exact (execute_mono _ _ (Nat.max_le.mp bounds.2).1).complete machine
  . rw [Lowering.blockStart, Blocks.Frames.execution]
    exact (Blocks.execution _ _ (Nat.max_le.mp bounds.2).2).complete machine

theorem realize {s : RuntimeState} {name : String} {body : Stmt}
    (typed : checkProgram p = .ok ())
    (entry : lookupFunction p p.entry = some (.mk p.entry [(name,.i32)] .i32 body))
    (scope : Statement.Supported body)
    (valid : Statement.Argv.Checks row.argv cs)
    (executed : executeWithFuel p row.args {} fuel (cs ++ row.calls) = (.returned (.i32 row.status), s))
    (consumed : s.remainingCalls = []) :
    Realized p row := by
  exact .intro cs (.intro valid (exactScript typed entry scope executed consumed))

def verifyPattern (typed : checkProgram p = .ok ()) (row : EntryCase) (depth : Nat)
    (flags : List Bool) : Except String (PLift (forall v, (Inputs.mk row.argv flags).Matches v ->
      Realized p {row with argv := v})) := do
  match hit : lookupFunction p p.entry with
  | some (.mk entry [(arg,.i32)] .i32 body) =>
    if named : entry = p.entry then
      if scope : Statement.accepts body then
        let .mk cs valid <- probes (.mk row.argv flags) depth (Lowering.start p row.argv.words.length depth)
        match run : executeWithFuel p row.args {} depth (cs ++ row.calls) with
        | (.returned (.i32 rc), s) =>
          if ok : rc = row.status /\ s.remainingCalls = [] then
            return .up (by
              rw [named] at hit
              rw [ok.1] at run
              intro v covers
              refine realize (fuel := depth) typed hit ((Statement.accepts_iff _).mp scope)
                (valid v covers) ?_ ok.2
              have same : v.words.length = row.argv.words.length := covers.1
              simpa only [args, count, same] using run)
          else throw "entry witness has incorrect status or unused service calls"
        | (.failed message,_) =>
          if message.contains "fuel exhausted" then throw "entry witness evaluation fuel exhausted"
          throw s!"entry witness failed to execute the reviewed service script: {message}"
        | _ => throw "entry witness failed to execute the reviewed service script"
      else throw "unsupported entry for witness"
    else throw "wrong entry for witness"
  | _ => throw "expected entry i32 -> i32 for witness"

def Scheduled (p : Program) (row : EntryCase) :=
  Realized p row /\ Schedule.Legal row.argv.words.length row.calls

def verify (typed : checkProgram p = .ok ()) (row : EntryCase) (depth : Nat) :
    Except String (PLift (Scheduled p row)) := do
  let .up all <- verifyPattern typed row depth []
  let .up legal <- Schedule.check row.argv.words.length row.calls
  return .up (.intro (all row.argv (Inputs.matches_sample _)) legal)

open Gnosis.Prover.Reasoning

def Family.Covers (p : Program) (f : Family) (a : Inputs) :=
  forall v, a.Matches v -> Realized p (f.atInput v) /\ Schedule.Legal v.words.length f.calls

def Family.Holds (p : Program) (f : Family) :=
  forall v, List.Mem v f.inputs -> f.Covers p v

def recovered (f : Family) := Schedule.Restored f.calls

private def verifyInputs (typed : checkProgram p = .ok ()) (depth : Nat) (f : Family) :
    (vs : List Inputs) -> Except String (PLift (forall v, List.Mem v vs -> f.Covers p v /\ recovered f))
  | [] => .ok (.up (fun _ h => nomatch h))
  | v :: vs => do
    let .up valid <- verifyPattern typed (f.atInput v.sample) depth v.extensible
    let .up legal <- Schedule.checkRestored v.sample.words.length f.calls
    let .up rest <- verifyInputs typed depth f vs
    return .up (by
      intro u member
      cases member with
      | head =>
        refine .intro ?_ legal.2
        intro a matchesInput
        refine .intro (valid a matchesInput) ?_
        rw [matchesInput.1]
        exact legal.1
      | tail _ h => exact rest _ h)

def validate (typed : checkProgram p = .ok ()) (depth : Nat) :
    Ground.Oracle (fun f => Family.Holds p f /\ recovered f) := fun f => do
  let .up inputs <- verifyInputs typed depth f f.inputs
  return .up (by
    refine .intro (fun a hit => (inputs a hit).1) ?_
    have live := f.nonempty
    cases eq : f.inputs with
    | nil => simp [eq] at live
    | cons a tail => exact (inputs a (by rw [eq]; exact .head _)).2)

/-- The next observable request is determined before receiving its
answer at every proper prefix, in both abstract target models. -/
theorem Realized.prefixes (run : Realized p row) :
    exists reads, Statement.Argv.Checks row.argv reads /\
      Statement.Returns p row.args (reads ++ row.calls) (.i32 row.status) [] /\
      exists bound, forall f, bound <= f -> forall before e after,
        events (reads ++ row.calls) = before ++ e :: after ->
        (exists k, (Lowering.start p row.argv.words.length f).follow before =
          some (.ask e.symbol e.args k)) /\
        exists k, (Lowering.blockStart p row.argv.words.length f).follow before =
          some (.ask e.symbol e.args k) := by
  let .intro reads (.intro valid (.intro source (.intro bound later))) := run
  refine .intro reads (.intro valid (.intro source (.intro bound ?_)))
  intro f large before e after split
  have both := (later f large).2
  rw [split] at both
  exact .intro (Trace.next both.1) (Trace.next both.2)

structure Checked (spec : String) (p : Program) (proof : String := "") where
  theory : Theory
  outline : Ground.Outline
  defined : Cli.Grammar.executions spec = .ok theory
  submitted : Cli.Grammar.submission proof (theory.atoms.map Prod.fst) = .ok outline
  derivation : Ground.Certified theory (Family.Holds p) outline
  registry : Ground.Supported (theory.meaning fun f => Family.Holds p f /\ recovered f) derivation.ctx
  rows : List EntryCase
  parsed : Cli.Grammar.witnesses spec = .ok rows
  certified : forall r, List.Mem r rows -> Scheduled p r

theorem Checked.conclusions {spec proof : String} (c : Checked spec p proof) :
    Ground.Supported (c.theory.meaning (Family.Holds p)) c.theory.claims :=
  c.derivation.sound

theorem Checked.required {spec proof : String} {rows : List EntryCase} (c : Checked spec p proof)
    (claims : Cli.Grammar.witnesses spec = .ok rows) (listed : List.Mem row rows) :
    Scheduled p row := by
  rw [c.parsed] at claims
  cases claims
  exact c.certified row listed

private def verifyAll (typed : checkProgram p = .ok ()) (depth : Nat) :
    (rows : List EntryCase) -> Except String (PLift (forall r, List.Mem r rows -> Scheduled p r))
  | [] => .ok (.up (fun _ h => nomatch h))
  | x :: xs => do
    let .up head <- verify typed x depth
    let .up tail <- verifyAll typed depth xs
    return .up (by
      intro r h
      cases h with
      | head => exact head
      | tail _ h => exact tail r h)

def check (spec : String) (typed : checkProgram p = .ok ()) (depth : Nat)
    (proof : String := "") (lib : Library := []) : Except String (Checked spec p proof) := do
  match ok : Cli.Grammar.witnesses spec with
  | .error err => throw err
  | .ok rows =>
    let .up all <- verifyAll typed depth rows
    match declared : Cli.Grammar.executions spec with
    | .error msg => throw s!"spec: {msg}"
    | .ok theory =>
      match given : Cli.Grammar.submission proof (theory.atoms.map Prod.fst) with
      | .error msg => throw s!"proof: {msg}"
      | .ok outline =>
        let .mk checked registry <- Ground.checkPair theory (validate typed depth) outline lib
        return .mk theory outline declared given checked registry rows ok all

end Gnosis.Verifier.Stream.EntryCase
