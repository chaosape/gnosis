import Verifier.CliDispatch
import Verifier.CliExitProof
import Verifier.InputDriver

/-! A tree proof can target either a direct entry or an input selector.
In the latter case, prove the caller's status and the final view request
against the same selector trace. -/
namespace Gnosis.Verifier.Stream.Exits
open Gnosis.Language Gnosis.Language.Tokens Gnosis.Prover.Reasoning
open Gnosis.Verifier.Cli.OptionCode (Sized)
open Gnosis.Verifier.Cli.OptionCode.Exit (Policy)
open Gnosis.Verifier.Cli.OptionCode.Tree (Early EntryAt)
open Gnosis.Verifier.Cli (Grammar)
open Gnosis.Libraries.Arguments (View)

def readSpec (spec : String) : Except String (Option Contract) := do
  let (_, text) <- splitHeader spec
  return (<- (do discard Grammar.parse; parse).run text).1

def readProof (spec proof : String) (plan : Option Contract) : Except String (Option Ground.Outline) := do
  let (_, text) <- splitHeader proof
  return (<- (do
    discard LinkProof.block
    discard (EntryCase.proofSection (Grammar.executionNames spec))
    parseProof plan).run text).1

open Gnosis.Verifier.Cli.Driver

def ViewStep (row final : EntryCase) :=
  final.calls = row.calls \/
    exists fits : Gnosis.Verifier.Cli.fits row.argv,
      final.calls = row.calls ++ [shift row.status (-1)] /\
      permits (.mk false row.argv fits) row.status (.i32 (-1)) (Gnosis.Libraries.Arguments.code row.argv)

def OutcomesUsing (run : EntryCase -> Prop) (parser : Program) (spec : String) (cmd : Cli.Command)
    (complete : EntryCase -> EntryCase) (k : Policy) :=
  forall argv, Sized argv ->
    (exists out, Grammar.Admits spec argv.words out /\ EntryAt parser argv cmd out) \/
    exists m i, Early k argv cmd [cmd.name] 0 argv.words m i /\
      forall err q,
        let row := m.expected argv i err q
        run (complete row) /\ ViewStep row (complete row) /\
          forall limit, ServiceTrace.Complete argv limit row.calls []

def Outcomes (p : Program) := OutcomesUsing (EntryCase.Realized p)

variable {li ls lb lp : String}
  {p : Program} {spec proof : String} {cmd : Cli.Command}

theorem Outcomes.admitted {parser : Program} {k : Policy} {finish : EntryCase -> EntryCase}
    {argv : View} {out : Gnosis.Verifier.Cli.Selection}
    (lib : Gnosis.Verifier.Cli.Verified li ls lb lp) (review : Grammar.Reviewed spec (some cmd))
    (checked : Outcomes p parser spec cmd finish k) (size : Sized argv)
    (ok : Grammar.Admits spec argv.words out) : EntryAt parser argv cmd out := by
  rcases checked argv size with chosen | early
  . let .intro other (.intro accepted hit) := chosen
    let .intro g (.intro hg picked) := ok
    let .intro h (.intro hh result) := accepted
    rw [hg] at hh
    cases hh
    rw [picked] at result
    cases result
    exact hit
  let .intro _ (.intro _ (.intro reason _)) := early
  exact False.elim (reason.excludes ((Grammar.reviewed_iff review lib ..).mp ok))

def direct (lib : Gnosis.Verifier.Cli.Verified li ls lb lp)
    (typed : checkProgram p = .ok ()) (covered : Statement.covers p)
    (review : Grammar.Reviewed spec (some cmd)) :
    Ground.Oracle (Outcomes p p spec cmd id) := fun k => do
  if k.diagnostic != 2 then throw "the quoted argument must go to stderr"
  let .up checked <- Gnosis.Verifier.Cli.OptionCode.Tree.check p lib.lib cmd k
  return .up (by
    let .intro _ (.intro _ (.intro entry root)) := checked
    intro argv size
    rcases Gnosis.Verifier.Cli.OptionCode.Tree.total typed covered entry root lib rfl size with ok | early
    . let .intro out (.intro run hit) := ok
      exact .inl (.intro out (.intro ((Grammar.reviewed_iff review lib ..).mpr run) hit))
    let .intro m (.intro i (.intro why run)) := early
    exact .inr (.intro m (.intro i (.intro why (fun err q => .intro (run err q)
      (.intro (.inl rfl) (Gnosis.Verifier.Cli.OptionCode.Exit.Message.services m argv i err q)))))))

def complete (row : EntryCase) :=
  if row.status = -1 then {row with status := 0}
  else {row with calls := row.calls ++ [shift row.status (-1)], status := 1}

theorem resume {row : EntryCase} (route : Linked p) (covered : Statement.covers p)
    (typed : checkProgram (main p) = .ok ()) (size : Sized row.argv)
    (selected : EntryCase.Realized (selector p) row)
    (stop : row.status = -1 \/ row.status = 0) :
    EntryCase.Realized (main p) (complete row) := by
  let .intro reads (.intro valid sel) := selected
  have final : Statement.Returns (main p) (complete row).args (reads ++ (complete row).calls)
      (.i32 (complete row).status) [] := by
    rcases stop with showPage | failure
    . rw [complete,ite_eq_left showPage]
      have run := route.execution covered size.1 sel.1 (.display showPage)
      rw [List.append_nil] at run
      exact run
    . rw [complete,ite_eq_right (by rw [failure]; decide : Not (row.status = -1))]
      have invalid : Gnosis.Verifier.Cli.launch row.argv row.status = .exit 1 := by
        rw [failure]; rfl
      have run := route.execution covered size.1 sel.1 (.reject invalid)
      rw [List.append_assoc] at run
      exact run
  have entry : lookupFunction (main p) (main p).entry = some
      (.mk (main p).entry [(route.names.argc,.i32)] .i32
        (body route.names p.entry route.pick route.copy)) := route.driver
  have scope := (Statement.covers_iff p).mp covered _ (List.mem_of_find?_eq_some route.driver)
  let .intro n later := (Statement.entry_iff (main p) (complete row).args
    (by intro fn found; rw [entry] at found; cases found; exact scope) ..).mp final
  have same : (complete row).argv = row.argv := by unfold complete; split <;> rfl
  exact EntryCase.realize (s := {}) typed entry scope (by rw [same]; exact valid)
    (later n (Nat.le_refl _)) rfl

def selectorPolicy (k : Policy) : Policy := .mk k.output (-1) 0 k.diagnostic 0

def ViaSelectorUsing (run : EntryCase -> Prop) (p : Program) (spec : String) (cmd : Cli.Command) (k : Policy) :=
  k.success = 0 /\ k.failure = 1 /\ k.error = 1 /\
    OutcomesUsing run (selector p) spec cmd complete (selectorPolicy k)

def ViaSelector (p : Program) := ViaSelectorUsing (EntryCase.Realized (main p)) p

theorem stops {k : Policy} {argv : View} {c : Cli.Command} {path : List String}
    {off : Nat} {args : List Gnosis.Verifier.Cli.Arg} {m i}
    (why : Early (selectorPolicy k) argv c path off args m i) :
    (m.good = 0 \/ m.good = -1) /\ m.bad = 0 := by
  have one (path c z) :
      let msg := Gnosis.Verifier.Cli.OptionCode.Exit.messageAt path (selectorPolicy k) c z
      (msg.good = 0 \/ msg.good = -1) /\ msg.bad = 0 := by
    cases z <;> simp only [Gnosis.Verifier.Cli.OptionCode.Exit.messageAt]
    all_goals try split
    all_goals first | exact .intro (.inl rfl) rfl | exact .intro (.inr rfl) rfl
  induction why with
  | child _ _ _ ih => exact ih
  | parsed | rejected | help | synopsis => exact one _ _ _
  | missing | unknown => exact .intro (.inl rfl) rfl

def via (lib : Gnosis.Verifier.Cli.Verified li ls lb lp) (route : Linked p)
    (launched : checkProgram (main p) = .ok ()) (typed : checkProgram (selector p) = .ok ())
    (covered : Statement.covers p) (review : Grammar.Reviewed spec (some cmd)) :
    Ground.Oracle (ViaSelector p spec cmd) := fun k => do
  if ok : k.success = 0 /\ k.failure = 1 /\ k.error = 1 then
    let .up checked <- direct lib typed covered review (selectorPolicy k)
    return .up (by
      refine .intro ok.1 (.intro ok.2.1 (.intro ok.2.2 ?_))
      intro argv size
      rcases checked argv size with good | exit
      . exact .inl good
      let .intro msg (.intro i (.intro why run)) := exit
      refine .inr (.intro msg (.intro i (.intro why ?_)))
      intro err q
      let row := msg.expected argv i err q
      have stop : row.status = -1 \/ row.status = 0 := by
        have status := stops why
        simp only [row, Gnosis.Verifier.Cli.OptionCode.Exit.Message.expected,
          Gnosis.Verifier.Cli.OptionCode.Exit.Message.status]
        split
        . exact .inr status.2
        exact status.1.symm
      refine .intro (resume route covered launched size (run err q).1 stop)
        (.intro ?_ (run err q).2.2)
      change ViewStep row (complete row)
      rcases stop with page | fail
      . rw [complete, ite_eq_left page]
        exact .inl rfl
      rw [complete, ite_eq_right (by rw [fail]; decide : Not (row.status = -1))]
      exact .inr (.intro size.1 (.intro rfl (rejection size.1 (by rw [fail]; rfl)))))
  throw "selector driver requires success 0 and failure 1"

inductive DriverProof (p : Program) (spec : String) :
    Option Cli.Command -> Option Contract -> Option Ground.Outline -> Type where
  | empty {target} : DriverProof p spec target none none
  | proved {target d o} : Ground.Certified d (ViaSelector p spec target) o ->
    DriverProof p spec (some target) (some d) (some o)

structure DriverChecked (p : Program) (spec proof : String) (cmd : Option Cli.Command) where
  plan : Option Contract
  outline : Option Ground.Outline
  declared : readSpec spec = .ok plan
  submitted : readProof spec proof plan = .ok outline
  checked : DriverProof p spec cmd plan outline

def checkDriver (v : Gnosis.Verifier.Cli.Verified li ls lb lp) (route : Linked p)
    (launched : checkProgram (main p) = .ok ()) (covered : Statement.covers p)
    (spec proof : String) (command : Option Cli.Command) (review : Grammar.Reviewed spec command)
    (lib : Library) : Except String (DriverChecked p spec proof command) := do
  match declared : readSpec spec with
  | .error msg => throw msg
  | .ok plan =>
    match submitted : readProof spec proof plan with
    | .error msg => throw msg
    | .ok outline =>
      match (dependent := true) plan, outline, command, review, declared, submitted with
      | none, none, _, _, d, s => return .mk none none d s .empty
      | some t, some o, some _cmd, ok, d, s =>
        match typed : checkProgram (selector p) with
        | .error msg => throw msg
        | .ok () =>
          let cert <- Ground.check t (via v route launched typed covered ok) o lib
          return .mk (some t) (some o) d s (.proved cert)
      | _, _, _, _, _, _ => throw "missing selector exit evidence"

end Gnosis.Verifier.Stream.Exits
