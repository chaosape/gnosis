import Verifier.Selector

/-! From the reviewed leaf grammar to the full copy application. No
selector replay, supplied read script or bound on evaluator fuel is
required. Help, rejected input and dispatch are outside this theorem. -/
namespace Gnosis.Verifier.CliCopy
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Libraries.Arguments (View)
open Gnosis.Language.Cli (Command)
open Cli.OptionCode (Sized)

variable {li ls lb lp impl spec mapping proof : String}
  {v : Cli.Verified li ls lb lp} {deps : List String} {argv : View}
  {cmd : Command} {r : Cli.Result} {path : List String}

private theorem project (c : Checked v impl spec mapping proof deps)
    {cert : Cli.OptionCode.Linked v.lib c.program "gnosis_inputs" cmd}
    (projection : Cli.OptionCode.Projects (Cli.OptionCode.options cmd) [] cert.tail)
    (state : Cli.OptionCode.ParsedExit cert argv path r) :
    exists reads, Statement.Argv.Checks argv reads /\
      Cli.Selector.SourceRun c.program argv reads (Cli.firstOperand argv r) := by
  let .intro pos (.intro ws (.intro reads (.intro reached _))) := state.reached
  have frame := Cli.OptionCode.frame cert.layout reached.last state.ordinary cert.name pos
  let .intro extra (.intro valid finish) := projection c.program argv (.start frame)
  have run := reached.resume _ _ _ finish
  have scope := (Statement.covers_iff c.program).mp c.coverage _
    (List.mem_of_find?_eq_some cert.actual)
  have allReads := Cli.OptionCode.appendChecks reached.valid valid
  refine .intro (reads ++ extra) (.intro allReads
    (.mk (.intro _ (.intro cert.actual (.intro rfl (.intro rfl (.intro scope ?_)))))))
  exact Statement.Argv.exact.mpr (.intro ((Statement.eventual scope c.program).mpr run.sound)
    (.intro _ (.intro (List.append_nil _).symm allReads)))

private theorem Checked.rules (c : Checked v impl spec mapping proof deps)
    (declared : c.inputs.command = some cmd) (leaf : cmd.children = []) :
    Nonempty (LinkProof.Checked (Cli.Grammar.claims spec) proof
      [LinkProof.selection, LinkProof.runs]) := by
  have rules := c.proofs
  rw [declared, LinkProof.required, leaf] at rules
  exact .intro rules

/-- Instantiate the submitted selection proof at this argument vector.
The two witnesses are fixed before the copy service supplies replies. -/
theorem Checked.select (c : Checked v impl spec mapping proof deps)
    (declared : c.inputs.command = some cmd) (leaf : cmd.children = [])
    (size : Sized argv) :
    Cli.Grammar.Admits spec argv.words (path,r) ->
    (exists reads, Statement.Argv.Checks argv reads /\
      Cli.Selector.SourceRun c.program argv reads (Cli.firstOperand argv r)) /\
    exists view, Cli.Handoff argv r view := by
  let .intro rules := c.rules declared leaf
  let .intro cert projection := c.first cmd declared leaf
  have reviewed := c.reviewed
  rw [declared] at reviewed
  exact rules.selectionRule _ (Cli.Invocation cmd argv.words (path,r))
    (Cli.OptionCode.ParsedExit cert argv path r) _ _
    (Cli.Grammar.reviewed_iff reviewed v ..).mp (cert.parse v leaf size)
    (project c (cert := cert) projection) (Cli.Invocation.handoff size.1)

/-- The same bound contract works for every admitted invocation. The
read script is generated before quantification over copy sessions.
The session and canonical error hypotheses describe the service model. -/
theorem Checked.successful (c : Checked v impl spec mapping proof deps)
    (out : Emitted c) (declared : c.inputs.command = some cmd) (leaf : cmd.children = []) :
    Compiler.compileProgram c.application = .ok out.ir /\
    exists s, List.Mem s c.core.contracts /\
    forall (argv : View) path r, Sized argv -> Cli.Grammar.Admits spec argv.words (path,r) ->
      r.operands.length < s.limit ->
      exists reads view, Statement.Argv.Checks argv reads /\
        Cli.Selector.SourceRun c.program argv reads (Cli.firstOperand argv r) /\
        Cli.Handoff argv r view /\
        Cli.Driver.Selection argv view (Cli.firstOperand argv r) (Int32.ofNat view.words.length) /\
        forall cs result, Copy.Session s.capacity view.words.length cs result ->
          (result.stopped = true -> Copy.Buffer.Canonical cs) ->
          Copy.Buffer.Guarantee c.program s.capacity view.words.length cs result /\
          MainRun c.application argv reads (Cli.firstOperand argv r) view.words.length cs result /\
          exists k, k <= view.words.length /\
            Copy.openedWords view cs = (view.words.take k).map some /\
            (result.failed = false -> k = view.words.length) := by
  let .intro compile (.intro s (.intro mem run)) := c.transfers out
  refine .intro compile (.intro s (.intro mem ?_))
  intro argv path r size ok bound
  let .intro rules := c.rules declared leaf
  let .intro (.intro reads (.intro valid source)) (.intro view sel) :=
    c.select declared leaf size ok
  have start := sel.start
  rw [<- sel.selected] at start bound
  have shift := Cli.Driver.selection size.1 start
  refine .intro reads (.intro view (.intro valid (.intro source (.intro sel (.intro shift ?_)))))
  intro cs result trace canonical
  refine rules.runRule
    (Cli.Selector.SourceRun c.program argv reads (Cli.firstOperand argv r))
    (Cli.Driver.Selection argv view (Cli.firstOperand argv r) (Int32.ofNat view.words.length))
    (Copy.Session s.capacity view.words.length cs result /\
      (result.stopped = true -> Copy.Buffer.Canonical cs)) _ _ _
    (fun h => run _ _ _ bound h.1 h.2) ?_ ?_ (.intro source shift) (.intro trace canonical)
  . exact fun h => c.throughMain size.1 h.1 ((Cli.Driver.selection_iff size.1).mp h.2.1) h.2.2
  . intro h
    apply h.2.1.operands
    let .intro off (.intro _ (.intro _ (.intro suffix _))) :=
      (Cli.launch_iff size.1).mp ((Cli.Driver.selection_iff size.1).mp h.1)
    have count := size.1
    rw [suffix]
    simp only [Cli.suffix, List.length_drop]
    unfold Cli.fits at count
    omega

end Gnosis.Verifier.CliCopy
