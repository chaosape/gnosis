import Libraries.Completion
import Verifier.StatementCompleteness
import Verifier.StatementFuel

/-! The logic chooses its own depth. The compiler and verifier clients
can use the same query regardless of the bound used in a test run. -/
namespace Gnosis.Verifier.Stream.Statement
open Gnosis.Language Gnosis.Libraries
open Statements.Completion (entry theory query)
open Primitive (Success)

def Finishes (ty : Ty) (a : Stmt) (env : EvalEnv) (cs : Calls)
    (z : EvalResult) (rest : Calls) :=
  ApiEmbedding.quoted theory entry
    (query (code ty a) (store env) (Embedded.calls cs) (result z) (Embedded.calls rest))

variable {env : EvalEnv} {s t : RuntimeState} {ty : Ty} {a : Stmt}
  {z : EvalResult} {cs rest : Calls} {p : Program} {n : Nat}

theorem bounded :
    Finishes ty a env cs z rest <-> exists k, Derives ty k a env cs z rest := by
  simp only [Finishes, Derives, ApiEmbedding.quoted_iff, Statements.Completion.exact]
  simp only [Api.adequate, Statements.RunAt]

theorem atFuel (scope : Supported a) (p : Program) (n : Nat) :
    Derives ty n a env cs z rest <->
    Success (evalStmt {} p ty env n a) {remainingCalls := cs} z {remainingCalls := rest} := by
  constructor
  . intro h; exact (sound (s := {remainingCalls := cs}) h p).1
  . intro h; exact (complete scope h).1

theorem eventual (scope : Supported a) (p : Program) :
    Finishes ty a env cs z rest <->
    exists n, forall m, n <= m ->
      Success (evalStmt {} p ty env m a) {remainingCalls := cs} z {remainingCalls := rest} := by
  rw [bounded]
  constructor
  . intro h
    let .intro k ok := h
    exact .intro k (fun _ le => fuel le ((atFuel scope p k).mp ok))
  . intro h
    let .intro k run := h
    exact .intro k ((atFuel scope p k).mpr (run k (Nat.le_refl _)))

theorem unique {z' rest'} (left : Finishes ty a env cs z rest)
    (right : Finishes ty a env cs z' rest') : z = z' /\ rest = rest' := by
  let .intro i first := bounded.mp left
  let .intro j second := bounded.mp right
  let dummy : Program := .mk "" [] ""
  have one := fuel (Nat.le_add_right i j) (sound (s := {remainingCalls := cs}) first dummy).1
  have two := fuel (Nat.le_add_left j i) (sound (s := {remainingCalls := cs}) second dummy).1
  have eq := one.symm.trans two
  exact .intro (Except.ok.inj (Prod.mk.inj eq).1)
    (congrArg RuntimeState.remainingCalls (Prod.mk.inj eq).2)

/-- At a given depth, failure includes missing replies, type faults
and fuel exhaustion. This theorem does not identify their causes. -/
theorem failure (scope : Supported a) (p : Program) (ty : Ty) (n : Nat)
    (env : EvalEnv) (s : RuntimeState) :
    (Not (exists z rest, Derives ty n a env s.remainingCalls z rest)) <->
      exists msg t, (evalStmt {} p ty env n a).run s = (.error msg,t) := by
  constructor
  . intro no
    cases eq : (evalStmt {} p ty env n a).run s with
    | mk outcome t =>
      cases outcome with
      | error msg => exact .intro msg (.intro t rfl)
      | ok z => exact (no (.intro z (.intro _ (complete scope eq).1))).elim
  . intro bad yes
    let .intro msg (.intro u err) := bad
    let .intro v (.intro tail proof) := yes
    have h := (sound (s := s) proof p).1
    rw [Success, err] at h
    cases h

/-- The existing executable entry convention zips actuals with the
formals after checking the arity. It assumes argument types on entry. -/
def parameters (fn : Function) (args : List Value) : EvalEnv :=
  .mk ((fn.params.zip args).map (fun e => (e.1.1, e.2)))

def Returns (p : Program) (args : List Value) (cs : Calls) (v : Value) (rest : Calls) :=
  exists fn, lookupFunction p p.entry = some fn /\ fn.params.length = args.length /\
    Finishes fn.result fn.body (parameters fn args) cs (.returned v) rest

theorem application {args : List Value} {fn : Function}
    (hit : lookupFunction p p.entry = some fn) (arity : fn.params.length = args.length)
    (v : Value) (n : Nat) (cs : Calls) (t : RuntimeState) :
    executeWithFuel p args {} n cs = (.returned v, t) <->
    Success (evalStmt {} p fn.result (parameters fn args) n fn.body)
      {remainingCalls := cs} (.returned v) t := by
  unfold executeWithFuel Success parameters
  simp only [hit, arity, bne_self_eq_false, Bool.false_eq_true, ite_false, runBind]
  generalize (evalStmt {} p fn.result
    {locals := (fn.params.zip args).map (fun e => (e.1.1, e.2))} n fn.body).run
    {remainingCalls := cs} = res
  cases res with
  | mk a s =>
    cases a with
    | error msg => constructor <;> intro eq <;> cases eq
    | ok r =>
      cases r with
      | continued => constructor <;> intro eq <;> cases eq
      | returned w =>
        simp [runPure]
        constructor
        . intro h; rw [h.1, h.2]
        . intro h; cases h; exact .intro rfl rfl

/-- Missing entry names, arity mismatches and fall-through cannot
witness a return. Only the selected entry must be in the stream subset. -/
theorem entry_iff (p : Program) (args : List Value)
    (scope : forall fn, lookupFunction p p.entry = some fn -> Supported fn.body)
    (cs : Calls) (v : Value) (rest : Calls) :
    Returns p args cs v rest <->
      exists n, forall m, n <= m ->
        executeWithFuel p args {} m cs = (.returned v, {remainingCalls := rest}) := by
  cases hit : lookupFunction p p.entry with
  | none =>
    simp [Returns, executeWithFuel, hit, failEval]
    exact fun x => .intro (.intro x (Nat.le_refl _)) (fun h => by cases h)
  | some fn =>
    by_cases arity : fn.params.length = args.length
    . simp only [Returns, hit, Option.some.injEq, exists_eq_left', arity, true_and,
        eventual (scope fn hit) p, application hit arity]
    . simp [Returns, executeWithFuel, hit, arity, failEval]
      exact fun x => .intro (.intro x (Nat.le_refl _)) (fun h => by cases h)

end Gnosis.Verifier.Stream.Statement
