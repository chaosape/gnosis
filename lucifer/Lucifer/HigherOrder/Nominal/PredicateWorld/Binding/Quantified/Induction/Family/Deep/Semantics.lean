import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Variance
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Legacy

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
open Inductive.Kernel.Predicate (Slot Valuation)
open Inductive.Mutual.Nested
open Lucifer.Nominal.Sets
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P : List (List (Ty S.arity))} {G K : List (Ty S.arity)}

/-- A history of ordinary parameters admits every supported environment.
    This is used for meaning equality, not to change a proof's actual history. -/
def parameterTerms : (G : List (Ty S.arity)) -> History S N [] G
  | [] => .empty
  | s :: G => .ordinary s (parameterTerms G)

def parameterScope (P : List (List (Ty S.arity))) (G : List (Ty S.arity)) : History S N P G :=
  match P with
  | [] => parameterTerms G
  | K :: P => .predicate K (parameterScope P G)

theorem parameterScopeLegal (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G) :
    Legal M (parameterScope P G) rho env := by
  induction P with
  | nil =>
    induction G with
    | nil => simp only [parameterScope, parameterTerms, Legal]
    | cons s G ih => simpa only [parameterScope, parameterTerms, Legal] using ih env.2
  | cons K P ih => simpa only [parameterScope, parameterTerms, Legal] using ih (fun i => rho (.there i))

/-- Compare least points from literal equation-meaning agreement. The old
    side supplies only semantic fixed-point and leastness laws, never proofs. -/
theorem leastAgreementOf (b : Inductive.Positive.Family S N R) (M : Scoped.SupportedModel S N)
    (rho : Valuation M P) (env : Environment M.toModel G)
    (equations : forall (v : Valuation M R) {J} (j : Slot R J) args,
      (bodies b j).interp M (Slots.join v rho) (joinEnvironment M J G args env) =
        Inductive.Positive.Pattern.evaluate M (fun i args => ((v i).toFun args).predicate.toFun) (b j) args) :
    @Eq (Valuation M R) (semanticLeast M rho env (bodies b)) (Inductive.Positive.familyLeast M b) := by
  have oldClosed : Prefixed M rho env (bodies b) (Inductive.Positive.familyLeast M b) := by
    intro J j args r member
    rw [equations, Legacy.oldFixedMeaning] at member
    exact member
  have newClosed : Prefixed M rho env (bodies b) (semanticLeast M rho env (bodies b)) :=
    Positive.semanticLeastPrefixed (bodiesPositive b) (parameterScope P G) M rho env (parameterScopeLegal M rho env)
  have oldBelow : Inductive.Kernel.Predicate.Family.Below M (Inductive.Positive.familyLeast M b)
      (semanticLeast M rho env (bodies b)) :=
    Inductive.Positive.familyLeastInduction M b (semanticLeast M rho env (bodies b)) (by
      intro J j args r member
      apply newClosed j args r
      rw [equations]
      exact member)
  funext J j
  apply Map.ext
  funext args
  apply ResourceAction.Assertion.ext M.action
  funext r
  apply propext
  exact .intro (fun member => semanticLeastBelowPrefixed M rho env (bodies b) _ oldClosed j args member)
    (oldBelow j args r)

mutual
  /-- Resource meanings agree for every legacy formula, including arbitrarily
      nested signed-positive families. No legality hypothesis is needed. -/
  theorem embedMeaning (M : Scoped.SupportedModel S N) {P G} (a : Inductive.Positive.Formula S N G)
      (rho : Valuation M P) (env : Environment M.toModel G) :
      (embed a).interp M rho env = Inductive.Positive.interp M a env := by
    match a with
    | .atom _ _ | .equal _ _ | .fresh _ _ _ _ | .one | .top | .zero => rfl
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [embed, Formula.interp, Inductive.Positive.interp, embedMeaning M a, embedMeaning M b]
    | .bang a | .all s a | .ex s a | .nabla s allowed a =>
      simp only [embed, Formula.interp, Inductive.Positive.interp, embedMeaning M a]
    | .mu b i args =>
      have equations : forall (v : Valuation M _) {J} (j : Slot _ J) vs,
          (bodies b j).interp M (Slots.join v rho) (joinEnvironment M J G vs env) =
            Inductive.Positive.Pattern.evaluate M (fun i args => ((v i).toFun args).predicate.toFun) (b j) vs := by
        intro v J j vs
        rw [bodies, raise, Formula.interpSubstitution, formalEnvironment, patternMeaning]
      change (leastAt (bodies b) i args).interp M rho env = _
      rw [<- leastOpen (bodies b) i args, Formula.openArgumentsMeaning]
      change ((semanticLeast M rho env (bodies b) i).toFun (substituteEnvironment M.toModel args env)).predicate.toFun = _
      exact congrArg (fun v : Valuation M _ => ((v i).toFun (substituteEnvironment M.toModel args env)).predicate.toFun)
        (leastAgreementOf b M rho env equations)
  termination_by structural a

  theorem patternMeaning (M : Scoped.SupportedModel S N) {R P G sign} (a : Inductive.Positive.Pattern S N R sign G)
      (v : Valuation M R) (rho : Valuation M P) (env : Environment M.toModel G) :
      (pattern a).interp M (Slots.join v rho) env =
        Inductive.Positive.Pattern.evaluate M (fun i args => ((v i).toFun args).predicate.toFun) a env := by
    match a with
    | .recur i args => simp only [pattern, Formula.interp, Slots.joinLeft, Inductive.Positive.Pattern.evaluate]
    | .fixed a => exact embedMeaning M a _ env
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [pattern, Formula.interp, Inductive.Positive.Pattern.evaluate, patternMeaning M a, patternMeaning M b]
    | .bang a | .all s a | .ex s a | .nabla s allowed a =>
      simp only [pattern, Formula.interp, Inductive.Positive.Pattern.evaluate, patternMeaning M a]
  termination_by structural a
end

theorem bodiesMeaning (M : Scoped.SupportedModel S N) (b : Inductive.Positive.Family S N R)
    (rho : Valuation M P) (env : Environment M.toModel G) (v : Valuation M R)
    (i : Slot R K) (args : Environment M.toModel K) :
    (bodies b i).interp M (Slots.join v rho) (joinEnvironment M K G args env) =
      Inductive.Positive.Pattern.evaluate M (fun i args => ((v i).toFun args).predicate.toFun) (b i) args := by
  rw [bodies, raise, Formula.interpSubstitution, formalEnvironment, patternMeaning]

theorem leastAgreement (M : Scoped.SupportedModel S N) (b : Inductive.Positive.Family S N R)
    (rho : Valuation M P) (env : Environment M.toModel G) :
    @Eq (Valuation M R) (semanticLeast M rho env (bodies b)) (Inductive.Positive.familyLeast M b) :=
  leastAgreementOf b M rho env (fun v _ i args => bodiesMeaning M b rho env v i args)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
