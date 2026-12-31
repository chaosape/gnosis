import Verifier.StatementSafety

/-! Apply the statement rules to the exact checked entry. The service
chooses the responses to requests. A return must discharge the client's
postcondition. A finite cutoff and an unanswered request are distinct. -/
namespace Gnosis.Verifier.Stream.Statement
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)

def exits {S : Type} (post : Value -> S -> Prop) : EvalResult -> S -> Prop
  | .returned v => post v
  | .continued _ => fun _ => False

structure EntrySafe {S : Type} (step : S -> StreamCall -> S -> Prop) (inv : S -> Prop)
    (p : Program) (args : List Value) (s : S) (post : Value -> S -> Prop) where
  fn : Function
  checked : checkProgram p = .ok ()
  entry : lookupFunction p p.entry = some fn
  arguments : entryMatches p args = true
  scope : Supported fn.body
  body : SafeStmt step inv p fn.result (parameters fn args) s fn.body (exits post)

namespace EntrySafe
variable {S : Type} {step : S -> StreamCall -> S -> Prop} {inv : S -> Prop}
  {p : Program} {args : List Value} {s t : S} {post : Value -> S -> Prop}
  {cs rest : Calls} {n : Nat} {v : Value}

theorem arity (h : EntrySafe step inv p args s post) : h.fn.params.length = args.length := by
  have ok := h.arguments
  simp only [entryMatches, h.entry, Bool.and_eq_true, beq_iff_eq] at ok
  exact ok.1

/-- All the service effects and the client postcondition on an arbitrary
SL return. The input and output service states are shared by both proofs. -/
theorem replay {R : Api.Slots} {theory : Api.Program R} {slot : Slot R [U]}
    {encode : S -> Data} (h : EntrySafe step inv p args s post)
    (service : Agreement theory slot encode step)
    (proof : WithEffects theory slot (encode s) (encode t) h.fn.result h.fn.body
      (parameters h.fn args) cs (.returned v) rest) :
    inv t /\ post v t :=
  h.body.withEffects h.scope service proof

/-- Every completed interpreter execution with a legal consumed prefix
has an SL derivation with those same effects, including any unused replies. -/
theorem returned {R : Api.Slots} {theory : Api.Program R} {slot : Slot R [U]}
    {encode : S -> Data} {used : Calls} (h : EntrySafe step inv p args s post)
    (service : Agreement theory slot encode step)
    (path : Api.Path step s used t)
    (run : executeWithFuel p args {} n (used ++ rest) = (.returned v, {remainingCalls := rest})) :
    WithEffects theory slot (encode s) (encode t) h.fn.result h.fn.body
      (parameters h.fn args) (used ++ rest) (.returned v) rest /\ inv t /\ post v t := by
  have hit := (application h.entry h.arity ..).mp run
  have proof := (atFuel h.scope p n).mpr hit
  have full := (service.exact s t h.fn.result h.fn.body (parameters h.fn args)
    (used ++ rest) (.returned v) rest).mpr
      (.intro (bounded.mpr (.intro n proof)) (.intro used (.intro rfl path)))
  exact .intro full (h.replay service full)

private def action (h : EntrySafe step inv p args s post) (fuel : Nat) : Eval Value := do
  let z <- evalStmt {} p h.fn.result (parameters h.fn args) fuel h.fn.body
  match z with
  | .returned value => pure value
  | .continued _ => failEval s!"function {h.fn.name} fell through"

private def asResult : Outcome -> Except String Value
  | .returned x => .ok x
  | .failed msg => .error msg

private def outcomeOf : Prod (Except String Value) RuntimeState -> Prod Outcome RuntimeState
  | (.ok v, state) => (.returned v, state)
  | (.error msg, state) => (.failed msg, state)

private theorem runEq (h : EntrySafe step inv p args s post) (depth : Nat) (input : Calls) :
    executeWithFuel p args {} depth input =
      outcomeOf ((h.action depth).run {remainingCalls := input}) := by
  unfold executeWithFuel
  simp only [h.entry, h.arity, bne_self_eq_false, Bool.false_eq_true, ite_false]
  unfold action parameters
  simp only [runBind]
  generalize (evalStmt {} p h.fn.result
    {locals := (h.fn.params.zip args).map (fun entry => (entry.1.1, entry.2))} depth h.fn.body).run
      {remainingCalls := input} = pair
  cases pair with
  | mk result state =>
    cases result with
    | error => rfl
    | ok out => cases out <;> rfl

private theorem runAction {result : Outcome} {last : RuntimeState}
    (h : EntrySafe step inv p args s post)
    (run : executeWithFuel p args {} n cs = (result, last)) :
    (h.action n).run {remainingCalls := cs} = (asResult result, last) := by
  rw [h.runEq] at run
  generalize (h.action n).run {remainingCalls := cs} = pair at run |-
  cases pair with
  | mk out st => cases out <;> cases run <;> rfl

private theorem scripted (h : EntrySafe step inv p args s post) (fuel : Nat) :
    Scripted (h.action fuel) := by
  apply Scripted.bind (Scripted.statements p fuel _ _ h.scope)
  intro z
  cases z
  . apply Scripted.fail
  . apply Scripted.pureValue

private theorem safe (h : EntrySafe step inv p args s post) (fuel : Nat) :
    Safe step inv post s (h.action fuel) := by
  apply (h.body fuel).bind
  intro z u hu hz
  cases z
  . contradiction
  . exact .done hu hz

def Waiting (step : S -> StreamCall -> S -> Prop) (t : S) (msg : String) :=
  exists op xs, Enabled step t op xs /\ msg = s!"missing stream evidence for {op.signature.name}"

/-- Every depth has a legal interaction reaching a return or a cutoff.
This does not imply a uniform fuel bound or eventual return. -/
theorem possible (h : EntrySafe step inv p args s post) (fuel : Nat) :
    exists cs t outcome, Api.Path step s cs t /\ inv t /\
      executeWithFuel p args {} fuel cs = (outcome, {}) /\
      (match outcome with | .returned x => post x t | .failed msg => Limit msg) := by
  let .intro events (.intro u (.intro z (.intro path (.intro valid (.intro run ok))))) :=
    (h.safe fuel).realize
  refine .intro events (.intro u ?_)
  rw [h.runEq, run]
  cases z with
  | ok => exact .intro (.returned _) (.intro path (.intro valid (.intro rfl ok)))
  | error => exact .intro (.failed _) (.intro path (.intro valid (.intro rfl ok)))

/-- Each supplied script has a consumed prefix even on failure. Every
service path for that prefix preserves the invariant. Returns have the
joint SL proof and meet the postcondition. A leftover bad reply is
distinguished from waiting for a legal reply or exhausting depth. -/
theorem execution {R : Api.Slots} {theory : Api.Program R} {slot : Slot R [U]}
    {encode : S -> Data} (h : EntrySafe step inv p args s post)
    (service : Agreement theory slot encode step) (fuel : Nat) (input : Calls) :
    let (outcome, last) := executeWithFuel p args {} fuel input
    exists used rest, input = used ++ rest /\ last = {remainingCalls := rest} /\
      forall final, Api.Path step s used final -> inv final /\
        match outcome with
        | .returned x => post x final /\
            WithEffects theory slot (encode s) (encode final) h.fn.result h.fn.body
              (parameters h.fn args) input (.returned x) rest
        | .failed msg => Limit msg \/ Waiting step final msg \/ Scripted.Rejected rest msg := by
  cases run : executeWithFuel p args {} fuel input with
  | mk outcome last =>
    have eq := h.runAction run
    cases outcome with
    | returned x =>
      let .intro used (.intro split again) := (h.scripted fuel).replay (x := x) eq
      have frame : last = {remainingCalls := last.remainingCalls} := by
        have same := again last.remainingCalls
        rw [<- split] at same
        exact (Prod.mk.inj (eq.symm.trans same)).2
      refine .intro used (.intro last.remainingCalls (.intro split (.intro frame ?_)))
      intro final path
      subst input
      have hit := h.returned service path (run.trans (congrArg (Prod.mk (Outcome.returned x)) frame))
      exact .intro hit.2.1 (.intro hit.2.2 hit.1)
    | failed msg =>
      let .intro used (.intro diagnostic (.intro split (.intro frame (.intro fail why)))) :=
        (h.scripted fuel).stopped (msg := msg) eq
      refine .intro used (.intro last.remainingCalls (.intro split (.intro frame ?_)))
      intro final path
      let .intro _ (.intro valid obs) := (h.safe fuel).observe path fail rfl
      refine .intro valid ?_
      rcases why with same | invalid
      . subst diagnostic
        cases obs with
        | limit cut => exact Or.inl cut
        | waiting enabled => exact Or.inr (.inl (.intro _ (.intro _ (.intro enabled rfl))))
      . exact Or.inr (.inr invalid)

theorem prefixSafety {result : Outcome} {last : RuntimeState}
    (h : EntrySafe step inv p args s post) (path : Api.Path step s cs t)
    (run : executeWithFuel p args {} n cs = (result, last))
    (used : last.remainingCalls = []) :
    last = {} /\ inv t /\
      match result with
      | .returned x => post x t
      | .failed msg => Limit msg \/ Waiting step t msg := by
  let .intro same (.intro valid obs) := (h.safe n).observe path (h.runAction run) used
  refine .intro same (.intro valid ?_)
  cases result with
  | returned => cases obs with | done ok => exact ok
  | failed =>
    cases obs with
    | limit cut => exact Or.inl cut
    | waiting enabled => exact Or.inr (.intro _ (.intro _ (.intro enabled rfl)))

end EntrySafe
end Gnosis.Verifier.Stream.Statement
