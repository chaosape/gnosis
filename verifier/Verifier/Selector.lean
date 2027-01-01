import Verifier.CopyArguments

/-! Validate one successful invocation against the declaration saved at
specialization. Check the source and the structured target on the same
argument calls. The procedure that proposes those calls is independent. -/
namespace Gnosis.Verifier.Cli.Selector
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Language.Cli (Inputs Command)
open Gnosis.Libraries.Arguments (View)
open Gnosis.Compiler.Machine (events Word execute_mono Fits)

def fromWords (words : List Arg) : Except String {argv : View // argv.words = words} :=
  if clean : words.all (fun w => !(w.contains 0)) then
    .ok (.mk (.mk words (by
      intro w hit
      intro present
      have h := List.all_eq_true.mp clean w hit
      simp at h
      exact h present)) rfl)
  else .error "an argument contains a NUL byte"

def position (e : StreamCall) : Option (Prod Int32 Int64) :=
  match e.args with
  | [.i32 i, .i64 k] => some (i,k)
  | _ => none

def accepts (argv : View) (e : StreamCall) :=
  match position e with
  | some (i,k) => decide (e = Statement.Argv.read argv i k)
  | none => false

theorem accepts_iff (argv : View) (e : StreamCall) :
    accepts argv e = true <-> Statement.Argv.Valid argv e := by
  constructor
  . unfold accepts
    split
    . rename_i i k _
      exact fun h => .intro i (.intro k (of_decide_eq_true h))
    . simp
  . intro h
    let .intro i (.intro k eq) := h
    rw [eq]
    simp [accepts, position, Statement.Argv.read, Statement.Argv.call]

def entry (p : Program) := {p with entry := "gnosis_inputs"}

def answer (i : Int32) := Word.encode (.i32 i)

def arguments (argv : View) : List Value := [.i32 (Int32.ofNat argv.words.length)]

structure SourceRun (p : Program) (argv : View) (cs : Calls) (i : Int32) : Prop where
  executed : exists fn, lookupFunction p "gnosis_inputs" = some fn /\
    fn.params.map Prod.snd = [.i32] /\ fn.result = .i32 /\ Statement.Supported fn.body /\
    Statement.Argv.Runs argv fn.result fn.body (Statement.parameters fn (arguments argv))
      cs (.returned (.i32 i)) []

structure Evidence (inputs : Inputs) (p : Program) (argv : View) where
  cmd : Command
  declared : inputs.command = some cmd
  path : List String
  result : Result
  calls : Calls
  size : fits argv
  policy : Invocation cmd argv.words (path,result)
  source : SourceRun p argv calls (firstOperand argv result)
  target : exists fuel, (Lowering.start (entry p) argv.words.length fuel).follow (events calls) =
    some (.done (answer (firstOperand argv result)))

variable {inputs : Inputs} {p : Program} {argv : View}

theorem Evidence.handoff (e : Evidence inputs p argv) :
    exists view, Handoff argv e.result view :=
  Invocation.handoff e.size e.policy

theorem Evidence.checked (e : Evidence inputs p argv) : Statement.Argv.Checks argv e.calls := by
  let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ run)))) := e.source.executed
  let .intro used (.intro eq h) := (Statement.Argv.exact.mp run).2
  rwa [eq, List.append_nil]

/-- On this invocation the source and both targets agree on every
argument read and the final index. Smaller budgets may time out. -/
theorem Evidence.targets (e : Evidence inputs p argv) :
    let n := argv.words.length
    let cs := events e.calls
    let v := answer (firstOperand argv e.result)
    (exists bound, forall f, bound <= f ->
      (Lowering.start (entry p) n f).follow cs = some (.done v) /\
      (Lowering.blockStart (entry p) n f).follow cs = some (.done v)) /\
    forall f, Fits (Lowering.start (entry p) n f) cs v /\
      Fits (Lowering.blockStart (entry p) n f) cs v := by
  let .intro b h := e.target
  have target (f) (le : b <= f) :=
    (execute_mono _ _ le).complete h
  have blocks (f) (le : Compiler.Machine.Blocks.cost b <= f) :
      (Lowering.blockStart (entry p) argv.words.length f).follow (events e.calls) =
        some (.done (answer (firstOperand argv e.result))) := by
    rw [Lowering.blockStart, Compiler.Machine.Blocks.Frames.execution]
    exact (Compiler.Machine.Blocks.execution _ _ le).complete h
  refine .intro (.intro (max b (Compiler.Machine.Blocks.cost b)) ?_) ?_
  . intro f big
    exact .intro (target f (Nat.le_trans (Nat.le_max_left ..) big))
      (blocks f (Nat.le_trans (Nat.le_max_right ..) big))
  . intro f
    refine .intro ((execute_mono _ _ (Nat.le_max_left f b)).fits
      (target _ (Nat.le_max_right ..))) ?_
    have full := blocks _ (Nat.le_max_right f _)
    rw [Lowering.blockStart, Compiler.Machine.Blocks.Frames.execution] at full
    rw [Lowering.blockStart, Compiler.Machine.Blocks.Frames.execution]
    exact (Compiler.Machine.Blocks.execute_mono _ _ (Nat.le_max_left f _)).fits full

theorem SourceRun.execution {cs : Calls} {i : Int32} (h : SourceRun p argv cs i) :
    exists n, forall m, n <= m ->
      executeWithFuel (entry p) (arguments argv) {} m cs = (.returned (.i32 i), {}) := by
  let .intro fn (.intro hit (.intro args (.intro _ (.intro scope run)))) := h.executed
  have found : lookupFunction (entry p) (entry p).entry = some fn := hit
  apply (Statement.entry_iff _ _ _ _ _ []).mp
  . refine .intro fn (.intro found (.intro ?_ (Statement.Argv.exact.mp run).1))
    simpa [arguments] using congrArg List.length args
  . intro f eq
    rw [found] at eq
    cases eq
    exact scope

open Gnosis.Compiler.Machine (Trace event)

private theorem request {a b : StreamCall} (x : Statement.Argv.Valid argv a)
    (y : Statement.Argv.Valid argv b) (same : (event a).args = (event b).args) : a = b := by
  let .intro i (.intro k eq) := x
  let .intro j (.intro l other) := y
  subst a b
  simp [event, Statement.Argv.read, Statement.Argv.call, Word.encode, Int32.toBitVec_inj,
    Int64.toBitVec_inj] at same
  rw [same.1, same.2]

theorem determined {cs ds : Calls} {t : Trace Word} {x y : Word}
    (left : Statement.Argv.Checks argv cs) (right : Statement.Argv.Checks argv ds)
    (good : Fits t (events cs) x) (run : t.follow (events ds) = some (.done y)) :
    cs = ds /\ x = y := by
  induction cs generalizing ds t with
  | nil =>
    change Fits t [] x at good
    cases good with
    | timeout => cases ds <;> simp [Trace.follow, events] at run
    | done =>
      cases ds <;> simp [Trace.follow, events] at run
      exact .intro rfl run
  | cons e es ih =>
    change Fits t (.mk (event e).symbol (event e).args (event e).answer :: events es) x at good
    cases good with
    | timeout => cases ds <;> simp [Trace.follow, events] at run
    | ask cont =>
      cases ds with
      | nil => cases run
      | cons d ds =>
        simp only [events, List.map_cons, Trace.follow, Bool.and_eq_true, decide_eq_true_eq] at run
        split at run
        . rename_i eq
          have same := request (left _ (.head _)) (right _ (.head _)) eq.2
          subst d
          have tail := ih (fun _ hit => left _ (.tail _ hit)) (fun _ hit => right _ (.tail _ hit))
            cont run
          exact .intro (congrArg _ tail.1) tail.2
        . contradiction

/-- A different completed interaction using legal argument replies
cannot change the selected index, omit reads, or add extra reads. -/
theorem Evidence.unique (e : Evidence inputs p argv) {cs : Calls} {f : Nat} {w : Word}
    (replies : Statement.Argv.Checks argv cs)
    (run : (Lowering.start (entry p) argv.words.length f).follow (events cs) = some (.done w) \/
      (Lowering.blockStart (entry p) argv.words.length f).follow (events cs) = some (.done w)) :
    e.calls = cs /\ answer (firstOperand argv e.result) = w :=
  run.elim (determined e.checked replies (e.targets.2 f).1)
    (determined e.checked replies (e.targets.2 f).2)

private def replay (p : Program) (argv : View) (cs : Calls) (i : Int32) (fuel : Nat) :
    Except String (PLift (SourceRun p argv cs i)) := do
  match found : lookupFunction p "gnosis_inputs" with
  | none => throw "missing gnosis_inputs"
  | some fn =>
    if args : fn.params.map Prod.snd = [.i32] then
      if ret : fn.result = .i32 then
        if scope : Statement.accepts fn.body then
          if all : cs.all (accepts argv) then
            let env := Statement.parameters fn (arguments argv)
            match run : (evalStmt {} p fn.result env fuel fn.body).run {remainingCalls := cs} with
            | (.ok (.returned (.i32 reply)), t) =>
              if same : reply = i then
                if empty : t.remainingCalls = [] then
                  return .up (by
                    have supported := (Statement.accepts_iff _).mp scope
                    have d := (Statement.complete supported (p := p) (ty := fn.result)
                      (env := env) (n := fuel) (s := {remainingCalls := cs})
                      (z := .returned (.i32 reply)) (t := t) run).1
                    rw [same, empty] at d
                    refine .mk (.intro fn (.intro found (.intro args (.intro ret (.intro supported
                      (Statement.Argv.exact.mpr (.intro (Statement.bounded.mpr (.intro fuel d))
                        (.intro cs (.intro (List.append_nil _).symm ?_)))))))))
                    . exact fun x hit => (accepts_iff ..).mp (List.all_eq_true.mp all x hit))
                else throw "selector left argument calls unused"
              else throw "selector disagrees with the first operand of the declared command"
            | _ => throw "selector source replay did not return an index"
          else throw "invalid selector argument call"
        else throw "unsupported selector body"
      else throw "selector result must be i32"
    else throw "selector must take one i32"

def check {li ls lb lp : String} (v : Verified li ls lb lp) (inputs : Inputs)
    (p : Program) (argv : View) (cs : Calls) (fuel : Nat) :
    Except String (Evidence inputs p argv) := do
  if size : argv.words.length + 1 < 2^31 then
    match decl : inputs.command with
    | none => throw "selector checking requires Cli.command"
    | some cmd =>
      match ok : invoke v.select cmd argv.words with
      | none => throw "expected a successful application invocation"
      | some (path,r) =>
        let i := firstOperand argv r
        let .up source <- replay p argv cs i fuel
        match h : (Lowering.start (entry p) argv.words.length fuel).follow (events cs) with
        | some (.done w) =>
          if same : w = answer i then
            return .mk cmd decl path r cs size (v.invoke_iff.mp ok) source
              (.intro fuel (by rw [same] at h; exact h))
          else throw "target selector returned a different index"
        | _ => throw "target selector did not finish on the source calls"
  else throw "argument count exceeds the signed i32 ABI"

end Gnosis.Verifier.Cli.Selector

namespace Gnosis.Verifier.CliCopy
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Libraries.Arguments (View)

/-- One certificate ties the declaration and selector execution to the
copy theorem for every admitted session on the selected operands. -/
structure Invocation {li ls lb lp impl spec mapping proof : String}
    {v : Cli.Verified li ls lb lp} {deps : List String}
    (c : Checked v impl spec mapping proof deps) (words : List Cli.Arg) where
  argv : View
  input : argv.words = words
  selected : Cli.Selector.Evidence c.inputs c.program argv
  emitted : Emitted c
  range : forall s, List.Mem s c.core.contracts -> selected.result.operands.length < s.limit

/-- One schedule from the original argument vector to process status.
The first index is the selector's actual result. The count is the
response of the explicit argument-view service on that index. -/
def MainRun (p : Program) (argv : View) (reads : Calls) (first : Int32)
    (n : Nat) (cs : Calls) (r : Copy.Result) :=
  let all := reads ++ Cli.Driver.shift first (Int32.ofNat n) :: cs
  let exit := Copy.status r.failed
  Statement.Returns p (Cli.Selector.arguments argv) all (.i32 exit) [] /\
    Executes p argv.words.length all exit /\ Copy.TargetRun p argv.words.length all r

theorem Checked.throughMain {li ls lb lp impl spec mapping proof : String}
    {v : Cli.Verified li ls lb lp} {deps : List String}
    (c : Checked v impl spec mapping proof deps) {argv view : View} {reads cs : Calls}
    {first : Int32} {cap n : Nat} {r : Copy.Result}
    (size : Cli.fits argv) (selected : Cli.Selector.SourceRun c.program argv reads first)
    (start : Cli.launch argv first = .start view (Int32.ofNat n))
    (copied : Copy.Buffer.Guarantee c.program cap n cs r) :
    MainRun c.application argv reads first n cs r := by
  let .intro f (.intro hit (.intro args (.intro _ (.intro _ run)))) := selected.executed
  have sel : Statement.Returns (Cli.Driver.selector c.program) (Cli.Selector.arguments argv)
      reads (.i32 first) [] := by
    refine .intro f (.intro hit (.intro ?_ (Statement.Argv.exact.mp run).1))
    simpa [Cli.Selector.arguments] using congrArg List.length args
  let .intro t actual := copied.realizes
  let .intro g (.intro found (.intro arity path)) := actual.execution
  have stream : Statement.Returns c.program [.i32 (Int32.ofNat n)] cs
      (.i32 (Copy.status r.failed)) [] :=
    .intro g (.intro found (.intro arity ((Copy.Buffer.exact ..).mp path).1))
  have complete := c.route.execution c.coverage size sel (.start start stream)
  have executed : Executes c.application argv.words.length
      (reads ++ Cli.Driver.shift first (Int32.ofNat n) :: cs) (Copy.status r.failed) :=
    (c.correspondence "gnosis_main" _ _ _ []).mp complete
  have scope := (Statement.covers_iff c.program).mp c.coverage _
    (List.mem_of_find?_eq_some c.route.driver)
  exact .intro complete (.intro executed
    (Copy.TargetRun.ofExecution (p := c.application) c.launched c.route.driver scope executed))

theorem Checked.operands {li ls lb lp impl spec mapping proof : String}
    {v : Cli.Verified li ls lb lp} {deps : List String}
    (c : Checked v impl spec mapping proof deps) {words : List Cli.Arg}
    (inv : Invocation c words) :
    let argv := inv.argv
    let e := inv.selected
    argv.words = words /\ c.inputs.command = some e.cmd /\
    (Cli.Invocation e.cmd words (e.path, e.result) /\
      Cli.Grammar.Admits spec words (e.path, e.result)) /\
    Compiler.compileProgram c.application = .ok inv.emitted.ir /\
    Cli.Selector.SourceRun c.program argv e.calls (Cli.firstOperand argv e.result) /\
    exists s, List.Mem s c.core.contracts /\
      exists view, Cli.Handoff argv e.result view /\ view.words.length < s.limit /\
      Cli.Driver.Selection argv view (Cli.firstOperand argv e.result)
        (Int32.ofNat view.words.length) /\
      forall cs r, Copy.Session s.capacity view.words.length cs r ->
        (r.stopped = true -> Copy.Buffer.Canonical cs) ->
        Copy.Buffer.Guarantee c.program s.capacity view.words.length cs r /\
        MainRun c.application argv e.calls (Cli.firstOperand argv e.result) view.words.length cs r /\
        exists k, k <= view.words.length /\
          Copy.openedWords view cs = (view.words.take k).map some /\
          (r.failed = false -> k = view.words.length) := by
  let e := inv.selected
  let .intro compile (.intro s (.intro mem run)) := c.transfers inv.emitted
  have reviewed := c.reviewed
  rw [e.declared] at reviewed
  have policy : Cli.Invocation e.cmd words (e.path, e.result) :=
    Eq.mp (congrArg (fun xs => Cli.Invocation e.cmd xs (e.path, e.result)) inv.input) e.policy
  refine .intro inv.input (.intro e.declared (.intro
    (.intro policy ((Cli.Grammar.reviewed_iff reviewed v ..).mpr policy))
    (.intro compile (.intro e.source (.intro s (.intro mem ?_))))))
  let .intro view sel := e.handoff
  have bound : view.words.length < s.limit := by rw [sel.selected]; exact inv.range s mem
  refine .intro view (.intro sel (.intro bound (.intro ?_ ?_)))
  . apply Cli.Driver.selection e.size
    rw [sel.selected]
    exact sel.start
  intro cs r trace errors
  have small : view.words.length < 2^31 := by
    let .intro _ (.intro _ (.intro _ (.intro split _))) := e.policy.accounting
    have size := e.size
    rw [sel.selected]
    unfold Cli.fits at size
    rw [split, List.length_append] at size
    omega
  have copied := run _ _ _ bound trace errors
  have start := sel.start
  rw [<- sel.selected] at start
  exact .intro copied (.intro (c.throughMain e.size e.source start copied) (trace.operands small))

end Gnosis.Verifier.CliCopy
