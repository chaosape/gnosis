import Libraries.Effects
import Verifier.StatementExecution

/-! A single closed SL call runs a statement and checks a service
transition for each consumed reply. The typed step relation appears
only in the comparison theorem. -/
namespace Gnosis.Verifier.Stream.Statement
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Object
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Embedded (calls)

variable {R : Api.Slots} {S : Type} {p : Api.Program R} {i : Slot R [U]}
  {encode : S -> Data} {step : S -> StreamCall -> S -> Prop}

def WithEffects (p : Api.Program R) (i : Slot R [U]) (s t : Data)
    (ty : Ty) (a : Stmt) (env : EvalEnv) (cs : Calls) (z : EvalResult) (rest : Calls) :=
  ApiEmbedding.quoted (Effects.theory p i) Effects.entry
    (Effects.query s t (code ty a) (store env) (calls cs) (result z) (calls rest))

/-- Decoding must work for arbitrary successor trees. Checking only
preselected typed endpoints would allow paths through malformed states. -/
structure Agreement (p : Api.Program R) (i : Slot R [U]) (encode : S -> Data)
    (step : S -> StreamCall -> S -> Prop) : Prop where
  injective : forall {s t}, encode s = encode t -> s = t
  transition : forall s e d,
    Api.Provable p i (Effects.packet (encode s) (Primitive.call e) d) <->
    exists t, d = encode t /\ step s e t

theorem Agreement.paths (ok : Agreement p i encode step) (s t : S) (cs rest : Calls) :
    Effects.Checks p i (encode s) (calls cs) (calls rest) (encode t) <->
    exists used, cs = used ++ rest /\ Api.Path step s used t := by
  constructor
  . induction cs generalizing s with
    | nil =>
      rw [Effects.peel]
      intro h
      rcases h with done | more
      . have same := ApiCode.list_injective Primitive.call_injective done.1
        have last := ok.injective done.2
        subst t
        exact .intro [] (.intro same (.nil _))
      . let .intro e (.intro tail (.intro mid (.intro eq _))) := more
        cases eq
    | cons e cs ih =>
      rw [Effects.peel]
      intro h
      rcases h with done | more
      . have same := ApiCode.list_injective Primitive.call_injective done.1
        have last := ok.injective done.2
        subst t
        exact .intro [] (.intro same (.nil _))
      . let .intro event (.intro tail (.intro mid (.intro eq (.intro first next)))) := more
        change Data.fork (Primitive.call e) (calls cs) = _ at eq
        cases eq
        let .intro u (.intro val hit) := (ok.transition ..).mp first
        subst mid
        let .intro used (.intro split path) := ih u next
        exact .intro (e :: used) (.intro (by rw [split]; rfl) (.cons hit path))
  . intro h
    let .intro used (.intro eq path) := h
    clear h
    subst cs
    induction path with
    | nil => exact (Effects.peel ..).mpr (.inl (.intro rfl rfl))
    | cons first _ ih =>
      apply (Effects.peel ..).mpr
      exact .inr (.intro _ (.intro _ (.intro _ (.intro rfl
        (.intro ((ok.transition ..).mpr (.intro _ (.intro rfl first))) ih)))))

theorem Agreement.exact (ok : Agreement p i encode step) (s t : S)
    (ty : Ty) (a : Stmt) (env : EvalEnv) (cs : Calls) (z : EvalResult) (rest : Calls) :
    WithEffects p i (encode s) (encode t) ty a env cs z rest <->
    Finishes ty a env cs z rest /\
      exists used, cs = used ++ rest /\ Api.Path step s used t := by
  rw [WithEffects, Finishes, ApiEmbedding.quoted_iff, ApiEmbedding.quoted_iff,
    Effects.exact, ok.paths]

theorem Agreement.eventual (ok : Agreement p i encode step) (s t : S)
    (ty : Ty) (a : Stmt) (env : EvalEnv) (cs : Calls) (z : EvalResult) (rest : Calls)
    (scope : Supported a) (prog : Program) :
    WithEffects p i (encode s) (encode t) ty a env cs z rest <->
    (exists n, forall m, n <= m ->
      Primitive.Success (evalStmt {} prog ty env m a) {remainingCalls := cs} z
        {remainingCalls := rest}) /\
    exists used, cs = used ++ rest /\ Api.Path step s used t := by
  rw [ok.exact, Statement.eventual scope prog]

end Gnosis.Verifier.Stream.Statement
