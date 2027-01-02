import Verifier.DriverCoverage
import Verifier.Release

/-! A source-backed release check for readers with a CLI, a stream
path and an ordered operand fold. No certificate hints are needed.
The driver conclusions are extracted from the reviewed R formulas. -/
namespace Gnosis.Verifier.Release.Driver
open Gnosis.Verifier.Stream Scan.Driver
open Gnosis.Libraries.Arguments (View)
open Gnosis.Verifier.Cli.OptionCode (Sized)
open Gnosis.Language (Program)
open Gnosis.Compiler.Machine (events)
open Symbolic.Resource (Clear)

structure Checked (i : Inputs) (p : Program) (ir : String) where
  li : String
  ls : String
  lb : String
  lp : String
  cli : Cli.Verified li ls lb lp
  command : Gnosis.Language.Cli.Command
  leaf : command.children = []
  contract : Scan.Contract
  plan : Selection command contract
  audited : Scan.resolve i.specification i.binding = .ok contract
  grammar : Cli.Grammar.Reviewed i.specification (some command)
  entry : p.entry = "gnosis_main"
  claims : forall x : Selection command contract, Claims x (File.Both p ir) i.specification cli

variable {i : Inputs} {p : Program} {review impl proof ir snapshot : String}

def inspect (e : Evidence i impl proof p snapshot)
    (file : Gnosis.Compiler.Machine.checked p = .ok ir) : Except String (Checked i p ir) :=
  match e with
  | .scan cli v => do
    match command : v.command with
    | none => throw "driver requires an argument grammar"
    | some cmd =>
      if leaf : cmd.children = [] then
        let x <- select cmd v.contract
        let artifact : Scan.Emitted v := .mk ir file
        let claims (x : Selection cmd v.contract) : Claims x (File.Both v.source ir) i.specification cli :=
          .mk (fun f => f.holds (artifact.filePaths command x.hasPaths))
            (x.files.holds (artifact.fileFold command x.hasFold))
            (x.early.holds (artifact.fileExits command x.hasExits))
        return .mk _ _ _ _ cli cmd leaf v.contract x v.audited
          (by rw [<- command]; exact v.reviewed) v.named.2 claims
      throw "driver requires a leaf command"
  | _ => throw "expected a scan release with CLI exits and an operand fold"

def check (r : Receipt review impl proof ir) : Except String (Checked r.inputs r.source ir) :=
  inspect r.evidence r.emitted

/-- Each argument vector has an actual source execution and a decoded
execution of the same row. Use the file's very own argument probes to
obtain a full SL service path ending with no live buffer. -/
def Interaction (p : Program) (ir : String) (argv : View) (limit : Nat) :=
  exists (row : EntryCase), exists pre u out,
    row.argv = argv /\ EntryCase.Realized p row /\ Statement.Argv.Checks argv pre /\
    File.Included ir "gnosis_main" argv.words.length
      (events (pre ++ row.calls)) (.w32 row.status.toBitVec) /\
    (ServiceTrace.Linked argv limit (pre ++ row.calls) u out \/
     ServiceTrace.LinkedBy Scan.Fold.Protocol argv limit (pre ++ row.calls) u out) /\ Clear u

theorem Checked.interaction (v : Checked i p ir) (argv : View) (size : Sized argv)
    (limit : Nat) (room : v.plan.paths.channel.capacity <= limit)
    (space : v.plan.files.item.channel.capacity <= limit) : Interaction p ir argv limit := by
  let .intro row (.intro words (.intro runs (.intro input paths))) :=
    (v.claims v.plan).total argv size limit room space
  let .intro pre (.intro args file) := runs.2
  rw [words] at args
  rw [words,v.entry] at file
  rcases paths with plain | fold
  . have h := plain pre args
    let .intro u (.intro out path) := h.1
    exact .intro row (.intro pre (.intro u (.intro out (.intro words (.intro runs.1
      (.intro args (.intro file (.intro (.inl path) (h.2.2 u out path).1))))))))
  have h := fold pre args
  let .intro u (.intro out path) := h.1
  exact .intro row (.intro pre (.intro u (.intro out (.intro words (.intro runs.1
    (.intro args (.intro file (.intro (.inr path) (h.2.2 u out path).1))))))))

theorem guarantee (r : Receipt review impl proof ir) (v : Checked r.inputs r.source ir) :
    Copy.Interface.readInputs review = .ok r.inputs /\ review = r.canonical /\
    Scan.resolve r.inputs.specification r.inputs.binding = .ok v.contract /\
    Cli.Grammar.Reviewed r.inputs.specification (some v.command) /\
    Gnosis.Compiler.compileProgram r.source = .ok ir /\
    Claims v.plan (File.Both r.source ir) r.inputs.specification v.cli /\
    forall argv, Sized argv -> forall limit,
      v.plan.paths.channel.capacity <= limit -> v.plan.files.item.channel.capacity <= limit ->
        Interaction r.source ir argv limit :=
  .intro r.reviewed (.intro r.exactReview (.intro v.audited (.intro v.grammar
    (.intro r.artifact.1 (.intro (v.claims v.plan) v.interaction)))))

def describe (r : Receipt review impl proof ir) (v : Checked r.inputs r.source ir) : String :=
  have _ := guarantee r v
  let x := v.plan
  "accepted reviewed driver claims and exact emitted IR" ++
    s!"\n  stdin: {x.reader.name}, nonempty operands: {x.files.name}, CLI exits: {x.early.name}" ++
    "\nEvery sized argv has a modeled interaction ending without a live buffer." ++
    "\nCovers the declared schedules with sufficient capacity. Excludes native execution."

def report (r : Receipt review impl proof ir) : Except String String :=
  (check r).map (describe r)

end Gnosis.Verifier.Release.Driver
