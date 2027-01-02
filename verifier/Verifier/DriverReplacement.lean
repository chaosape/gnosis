import Verifier.ReleaseDriver

/-! Compare releases with the same command and reviewed interface.
The parser can use different initial probes. On a common admitted
invocation the byte schedule, operand visits and replies are shared. -/
namespace Gnosis.Verifier.Release.Driver
open Gnosis.Verifier.Stream Scan.Driver
open Gnosis.Verifier.Cli (Grammar)
open Gnosis.Verifier.Cli.OptionCode
open Gnosis.Language (Program)
open Gnosis.Compiler.Machine (events)

def SameRow (p q : Program) (ir other : String) (row : EntryCase) :=
  EntryCase.Realized p row /\ EntryCase.Realized q row /\
  exists pre post, Statement.Argv.Checks row.argv pre /\ Statement.Argv.Checks row.argv post /\
    File.Included ir p.entry row.argv.words.length (events (pre ++ row.calls)) (.w32 row.status.toBitVec) /\
    File.Included other q.entry row.argv.words.length (events (post ++ row.calls)) (.w32 row.status.toBitVec) /\
    forall route limit input, ServiceTrace.CompleteBy route row.argv limit row.calls input ->
      let allowed := fun probes => ServiceTrace.LinkedBy route row.argv limit (probes ++ row.calls)
      (exists u out, allowed pre u out) /\
      forall u out, allowed pre u out <-> allowed post u out

variable {i j : Inputs} {p q : Program} {ir other : String}

theorem sameRow {row : EntryCase} (l : File.Both p ir row) (r : File.Both q other row) :
    SameRow p q ir other row := by
  let .intro pre (.intro a left) := l.2
  let .intro post (.intro b right) := r.2
  refine .intro l.1 (.intro r.1 (.intro pre (.intro post (.intro a (.intro b
    (.intro left (.intro right ?_)))))))
  intro route limit input complete
  have first := complete pre a
  have second := complete post b
  exact .intro first.1 (fun u out => (first.2.1 u out).trans (second.2.1 u out).symm)

theorem Checked.aligned (x : Checked i p ir) (y : Checked j q other)
    (inputs : i = j) (cmd : x.command = y.command) :
    Claims x.plan (File.Both q other) i.specification y.cli := by
  subst j
  have contract := Except.ok.inj (x.audited.symm.trans y.audited)
  have h := y.claims
  rw [<- cmd, <- contract] at h
  exact h x.plan

/-- The shared execution predicate satisfies all three driver
obligations, including the same diagnostic at the same bad argument. -/
theorem paired (x : Checked i p ir) (y : Checked j q other)
    (inputs : i = j) (cmd : x.command = y.command) :
    Claims x.plan (SameRow p q ir other) i.specification x.cli := by
  have first := x.claims x.plan
  have second := x.aligned y inputs cmd
  constructor
  . intro f
    refine .intro (first.paths f).1 ?_
    intro _ _ _ _ _ _ argv path r size admitted d mem matched choice err xs cs reads small
    have l := (first.paths f).2 _ _ _ _ x.cli rfl argv path r size admitted
      d mem matched choice err xs cs reads small
    have r := (second.paths f).2 _ _ _ _ y.cli rfl argv path r size admitted
      d mem matched choice err xs cs reads small
    exact .intro (sameRow l.1 r.1) l.2
  . refine .intro first.files.1 ?_
    intro _ _ _ _ _ _ argv path r size admitted many
    have l := first.files.2 _ _ _ _ x.cli rfl argv path r size admitted many
    have right := second.files.2 _ _ _ _ y.cli rfl argv path r size admitted many
    refine .intro l.1 (.intro l.2.1 ?_)
    intro fin vs matchesArgs
    have left := l.2.2 fin vs matchesArgs
    exact .intro (sameRow left.1 (right.2.2 fin vs matchesArgs).1) left.2
  . intro _ _ _ _ _ _
    have l := (first.early _ _ _ _ x.cli rfl).1
    have r := (second.early _ _ _ _ y.cli rfl).1
    have both : Exit.GuaranteeUsing (SameRow p q ir other) x.command x.plan.early.item := by
      constructor
      . intro argv result reason size parse exit err quoted
        have left := l.parsed argv result reason size parse exit err quoted
        have right := r.parsed argv result reason size parse exit err quoted
        exact .intro (sameRow left.1 right.1) left.2
      . intro argv f size bad
        let .intro a (.intro pos (.intro key firstExit)) := l.rejected argv f size bad
        let .intro b (.intro pos' (.intro _ secondExit)) := r.rejected argv f size bad
        rw [<- pos.unique pos', <- key _ b.matchesKey] at secondExit
        refine .intro a (.intro pos (.intro key ?_))
        intro err quoted
        have left := firstExit err quoted
        exact .intro (sameRow left.1 (secondExit err quoted).1) left.2
    refine .intro both ?_
    intro argv size
    rcases both.total x.leaf size with normal | exit
    . let .intro result accepted := normal
      exact .inl (.intro result ((Grammar.reviewed_iff x.grammar x.cli ..).mpr accepted))
    exact .inr exit

theorem replacement (x : Checked i p ir) (y : Checked j q other)
    (inputs : i = j) (cmd : x.command = y.command) :
    Claims x.plan (SameRow p q ir other) i.specification x.cli /\
    forall argv, Sized argv -> forall limit,
      x.plan.paths.channel.capacity <= limit -> x.plan.files.item.channel.capacity <= limit ->
      Served (SameRow p q ir other) argv limit :=
  let h := paired x y inputs cmd
  .intro h h.total

def compare {review impl proof alt altProof : String}
    (r : Receipt review impl proof ir) (s : Receipt review alt altProof other) :
    Except String String := do
  let x <- check r
  let y <- check s
  if cmd : x.command = y.command then
    have _ := replacement x y (Except.ok.inj (r.reviewed.symm.trans s.reviewed)) cmd
    return describe r x ++
      "\nBoth releases agree on admitted stdin and operand schedules and parsed early exits." ++
      "\nRejected argument diagnostics agree at the same offending position."
  throw "driver command mismatch"

end Gnosis.Verifier.Release.Driver
