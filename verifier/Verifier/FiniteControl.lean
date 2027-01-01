import Verifier.FiniteAssertions
import Verifier.StatementCoverage

/-! Check local contracts and guards against the exact service response
function. Then replay an independent R proof for all control edges.
The initial state, allowed states and return pairs are caller inputs. -/
namespace Gnosis.Verifier.Stream.Statement.Finite
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Object
open Logic.Reasoning.Higher.Wire (Raw)

inductive Outline (S : Type) where
  | block (body : Stmt) (pre next : Option S) (ret : Results S)
  | seq (left right : Outline S)
  | branch (e : Expr) (pre yes no : Option S) (left right : Outline S)
  | loop (e : Expr) (pre yes no : Option S) (body after : Outline S)

variable {S : Type} {state : S -> Data} {step : S -> StreamCall -> S -> Prop}
  {p : Program} {ty : Ty} {s : S} {env : EvalEnv} {d : Table S}
  {inv : Request.Invariant} {a b c : Option S} {e : Expr} {q : Results S}

def Outline.plan (state : S -> Data) : Outline S -> Control.Plan
  | .block body a b rs => .block body (start state a) (start state b) (outcomes state rs)
  | .seq x y => .seq (plan state x) (plan state y)
  | .branch e a b c x y =>
    .branch e (start state a) (start state b) (start state c) (plan state x) (plan state y)
  | .loop e a b c x y =>
    .loop e (start state a) (start state b) (start state c) (plan state x) (plan state y)

def Outline.first : Outline S -> Option S
  | .block _ a .. | .branch _ a .. | .loop _ a .. => a
  | .seq x _ => x.first

theorem Outline.requires (tree : Outline S) :
    (tree.plan state).requires = start state tree.first := by
  induction tree <;> simp [plan, Control.Plan.requires, first, *]

def fromState (d : Table S) (pre : Option S) (body : S -> Bool) :=
  pre.all fun s => d.allowed s && body s

private theorem enter (inj : Function.Injective state) {run : S -> Bool}
    (ok : fromState d a run = true) (ready : Control.accepts state (start state a) env s) :
    allowed d s /\ run s = true := by
  rw [(start_iff inj).mp ready] at ok
  exact Bool.and_eq_true_iff.mp ok

variable [DecidableEq S]

def guard (d : Table S) (e : Expr) (pre yes no : Option S) :=
  fromState d pre fun s => expr d {} s e fun v t =>
    match v with
    | .bool true => decide (yes = some t)
    | .bool false => decide (no = some t)
    | _ => false

def exitTest (next : Option S) (ret : Results S) : Test S EvalResult
  | .continued _, t => decide (next = some t)
  | .returned v, t => decide (Membership.mem ret (v,t))

def Outline.check (d : Table S) (ty : Ty) : Outline S -> Bool
  | .block body pre next ret =>
    fromState d pre fun s => stmt d ty {} s body (exitTest next ret)
  | .seq x y => check d ty x && check d ty y
  | .branch e a b c x y | .loop e a b c x y =>
    guard d e a b c && check d ty x && check d ty y

variable (service : Covers d.moves step) (inj : Function.Injective state)
  (preserves : forall u, allowed d u -> Request.valid state inv u)
include service inj preserves

theorem guard_safe (ok : guard d e a b c = true)
    (ready : Control.accepts state (start state a) env s) :
    SafeExpr step (Request.valid state inv) p env s e
      (Control.guardPost state env (start state b) (start state c)) := by
  have localOk := enter inj ok ready
  intro n
  apply ((expr_safe (p := p) service env localOk.1 localOk.2 n).mapInvariant preserves).consequence
  intro v t _ hit
  cases v <;> try contradiction
  rename_i flag
  cases flag <;> exact (start_iff inj).mpr (of_decide_eq_true hit)

theorem Outline.supported {tree : Outline S} (ok : tree.check d ty = true) :
    (tree.plan state).SupportedBy step state inv p ty := by
  induction tree <;> simp only [check, Bool.and_eq_true] at ok
  case block body pre next ret =>
    intro env s _ ready
    have localOk := enter inj ok ready
    intro n
    apply ((stmt_safe (p := p) service env localOk.1 localOk.2 n).mapInvariant preserves).consequence
    intro z t _ got
    let .intro y (.intro eq hit) := got
    subst z
    cases y with
    | continued g => exact (start_iff inj).mpr (of_decide_eq_true hit)
    | returned v => exact (outcomes_iff inj).mpr (of_decide_eq_true (p := Membership.mem ret (v,t)) hit)
  case seq x y left right => exact .intro (left ok.1) (right ok.2)
  all_goals
    rename_i e a b c x y left right
    exact .intro (fun _ _ _ ready => guard_safe service inj preserves ok.1.1 ready)
      (.intro (left ok.1.2) (right ok.2))
omit service inj preserves

structure Contract (S : Type) where
  initial : S
  states : List S
  results : Results S

def Contract.table (c : Contract S) (moves : Moves S) (heads : Heads S) : Table S :=
  .mk moves (fun u => decide (Membership.mem c.states u)) heads

def check (moves : Moves S) (state : S -> Data) (contract : Contract S)
    (fn : Function) (tree : Outline S) (raw : Raw) (heads : Heads S := []) :=
  decide (Membership.mem contract.states contract.initial) &&
    decide (tree.first = some contract.initial) &&
    Statement.accepts fn.body &&
    tree.check (contract.table moves heads) fn.result &&
    Control.Plan.check fn.body .bot (outcomes state contract.results) (tree.plan state) raw

variable {moves : Moves S} {contract : Contract S} {fn : Function}
  {tree : Outline S} {raw : Raw} {heads : Heads S} {values : List Value}

def entry (exact : Covers moves step) (injective : Function.Injective state)
    (typed : checkProgram p = .ok ()) (lookup : lookupFunction p p.entry = some fn)
    (inputs : entryMatches p values = true)
    (ok : check moves state contract fn tree raw heads = true) :
    Request.Entry step state (invariant state contract.states) p values contract.initial
      (outcomes state contract.results) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  have localProofs := Outline.supported (p := p) (d := contract.table moves heads) exact injective
    (fun u h => invariant_of (of_decide_eq_true (p := Membership.mem contract.states u) h)) ok.1.2
  refine Control.Plan.entry typed lookup inputs ((accepts_iff _).mp ok.1.1.2)
    localProofs ok.2 (invariant_of ok.1.1.1.1) ?_
  rw [Outline.requires]
  exact (start_iff injective).mpr ok.1.1.1.2

theorem returns {R : Api.Slots} {theory : Api.Program R} {slot : ApiEmbedding.Label R}
    {used rest : Calls} {t : S} {v : Value} {n : Nat}
    (exact : Covers moves step) (model : Agreement theory slot state step)
    (typed : checkProgram p = .ok ()) (lookup : lookupFunction p p.entry = some fn)
    (inputs : entryMatches p values = true)
    (ok : check moves state contract fn tree raw heads = true)
    (path : Api.Path step contract.initial used t)
    (run : executeWithFuel p values {} n (used ++ rest) =
      (.returned v, {remainingCalls := rest})) :
    List.Mem (v,t) contract.results :=
  (outcomes_iff (state := state) (fun _ _ h => model.injective h)).mp
    ((entry (state := state) exact (fun _ _ h => model.injective h) typed lookup inputs ok).returned model path run).2.2

-- A proof producer for identity and impossible edges. Replay checks
-- the resulting tree even if the proposed implications are wrong.
open Logic.Reasoning.Higher (Formula Tree)
def direct : Formula [] -> Tree []
  | .conj a b => .pair a b (direct a) (direct b)
  | .all x (.all y (.imp a b)) =>
    .allI x (.all y (.imp a b)) (.allI y (.imp a b) (.introImp a b
      (match a with
       | .bot => .absurd b (.hyp .bot)
       | _ => .hyp a)))
  | q => .hyp q

end Gnosis.Verifier.Stream.Statement.Finite
