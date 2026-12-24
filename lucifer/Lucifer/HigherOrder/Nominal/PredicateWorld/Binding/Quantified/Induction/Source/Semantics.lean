import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.SemanticLaws
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Variance
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Semantics
import Lucifer.HigherOrder.Nominal.Inductive.Positive.StrictSemantics
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template.SingleSemantics

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
open Inductive.Kernel.Predicate (Slot Template Definition Valuation)
open Inductive (predicateSpace)
open Lucifer.Nominal.Sets
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}
variable {G K : List (Ty S.arity)}

theorem closedMeaning (M : Scoped.SupportedModel S N) (a : Inductive.Kernel.Formula S N G)
    (rho : Valuation M P) (env : Environment M.toModel G) :
    (closed a).interp M rho env = Inductive.Kernel.interp M a env := by
  rw [closed, Family.Deep.embedMeaning, Inductive.Positive.Strict.embedInterp,
    Inductive.Mutual.Template.embedInterp]

/-- Compare a compiled local binder with the source supported least point.
    Both inclusions quantify over all supported invariants. -/
theorem localLeastAgreementOf (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (b : Definition S N P K K)
    (equation : forall (v : (predicateSpace M K).Carrier) args,
      (operator b).interp M (cons v rho) (joinEnvironment M K G args env) =
        Definition.evaluate M rho (fun args => (v.toFun args).predicate.toFun) b args) :
    semanticLeast M rho env (operator b) = Definition.least M rho b := by
  have oldClosed : Prefixed M rho env (operator b) (Definition.least M rho b) := by
    intro args r member
    rw [equation, <- Definition.operatorAgreement, Definition.leastFixed] at member
    exact member
  have newClosed : Prefixed M rho env (operator b) (semanticLeast M rho env (operator b)) :=
    (operatorPositive b).semanticLeastPrefixed (Family.Deep.parameterScope P G) M rho env (Family.Deep.parameterScopeLegal M rho env)
  apply M.action.relationBelowAntisymm
  . intro args r member
    exact semanticLeastBelowPrefixed M rho env (operator b) _ oldClosed args member
  . apply Definition.leastInduction M rho b
    intro args r member
    apply newClosed args r
    rw [equation]
    exact member

mutual
  theorem templateMeaning (M : Scoped.SupportedModel S N) {G} (a : Template S N P G)
      (rho : Valuation M P) (env : Environment M.toModel G) :
      (template a).interp M rho env = a.interp M rho env := by
    match a with
    | .hole i args => rfl
    | .fixed a => exact closedMeaning M a rho env
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [template, Formula.interp, Template.interp, templateMeaning M a, templateMeaning M b]
    | .bang a | .all s a | .ex s a | .nabla s allowed a =>
      simp only [template, Formula.interp, Template.interp, templateMeaning M a]
    | .mu b args =>
      have equation : forall (v : (predicateSpace M _).Carrier) vs,
          (operator b).interp M (cons v rho) (joinEnvironment M _ G vs env) =
            Definition.evaluate M rho (fun args => (v.toFun args).predicate.toFun) b vs := by
        intro v vs
        rw [operator, Formula.interpSubstitution, formalEnvironment, definitionMeaning]
      change (leastAt (operator b) args).interp M rho env = _
      rw [<- leastOpen (operator b) args, Formula.openArgumentsMeaning]
      change ((semanticLeast M rho env (operator b)).toFun (substituteEnvironment M.toModel args env)).predicate.toFun = _
      rw [localLeastAgreementOf M rho env b equation]
      rfl
  termination_by structural a

  theorem definitionMeaning (M : Scoped.SupportedModel S N) {K G} (b : Definition S N P K G)
      (rho : Valuation M P) (v : (predicateSpace M K).Carrier) (env : Environment M.toModel G) :
      (definition b).interp M (cons v rho) env =
        Definition.evaluate M rho (fun args => (v.toFun args).predicate.toFun) b env := by
    match b with
    | .recur args => rfl
    | .fixed a =>
      rw [definition, Formula.interpRename]
      exact templateMeaning M a rho env
    | .tensor a b | .conj a b | .plus a b =>
      simp only [definition, Formula.interp, Definition.evaluate, definitionMeaning M a, definitionMeaning M b]
    | .lolli a b =>
      simp only [definition, Formula.interp, Formula.interpRename, cons, Definition.evaluate, templateMeaning M a, definitionMeaning M b]
    | .bang a | .all s a | .ex s a | .nabla s allowed a =>
      simp only [definition, Formula.interp, Definition.evaluate, definitionMeaning M a]
  termination_by structural b
end

theorem operatorMeaning (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G)
    (b : Definition S N P K K) (v : (predicateSpace M K).Carrier) (args : Environment M.toModel K) :
    (operator b).interp M (cons v rho) (joinEnvironment M K G args env) =
      Definition.evaluate M rho (fun args => (v.toFun args).predicate.toFun) b args := by
  rw [operator, Formula.interpSubstitution, formalEnvironment, definitionMeaning]

theorem localLeastAgreement (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (b : Definition S N P K K) :
    semanticLeast M rho env (operator b) = Definition.least M rho b :=
  localLeastAgreementOf M rho env b (operatorMeaning M rho env b)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
