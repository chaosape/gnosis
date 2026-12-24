import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.FixedPoint
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Semantics
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Soundness

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Inductive.Kernel.Predicate (Valuation)
variable {S : Signature} {N : List (Ty S.arity)} {P G K}

theorem legalArguments (M : Scoped.SupportedModel S N) (h : History S N P G)
    (rho : Valuation M P) (env : Environment M.toModel G) (legal : Legal M h rho env)
    (K : List (Ty S.arity)) (args : Environment M.toModel K) :
    Legal M (Binding.History.arguments K h) rho (joinEnvironment M K G args env) := by
  induction K with
  | nil => exact legal
  | cons s K ih => exact ih args.2

/-- This agreement uses the independent core soundness theorem on the derived
    fold/unfold proofs. Unlike semantic leastness, it is not cut-independent. -/
theorem Positive.semanticFixedPoint {body : Operator S N P G K} (positive : Positive body)
    (h : History S N P G) (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (legal : Legal M h rho env)
    (args : Environment M.toModel K) (r) :
    ((semanticLeast M rho env body).toFun args).predicate.toFun r <->
      body.interp M (cons (semanticLeast M rho env body) rho) (joinEnvironment M K G args env) r := by
  have fold := soundness (positive.constructorTemplate h) M rho (joinEnvironment M K G args env)
    (legalArguments M h rho env legal K args) r
  have unfold := soundness (positive.unfoldTemplate h) M rho (joinEnvironment M K G args env)
    (legalArguments M h rho env legal K args) r
  rw [interpContextSingleton] at fold
  simp only [Quantified.interp] at fold
  rw [fillMeaning] at fold
  rw [interpContextSingleton] at unfold
  simp only [Quantified.interp] at unfold
  rw [fillMeaning] at unfold
  change ((((least body).abstract M).toFun (rho,env)).toFun args).predicate.toFun r <-> _
  rw [Formula.abstractMeaning]
  exact .intro unfold fold

theorem Positive.semanticLeastPrefixed {body : Operator S N P G K} (positive : Positive body)
    (h : History S N P G) (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (legal : Legal M h rho env) :
    Prefixed M rho env body (semanticLeast M rho env body) :=
  fun args r member => (positive.semanticFixedPoint h M rho env legal args r).mpr member

/-- A supported semantic least pre-fixed point, quantified over all supported
    invariants. The closure proof and the cut-independent minimality proof are
    separate dependencies, so neither is assumed as a model law. -/
theorem Positive.semanticLeastness {body : Operator S N P G K} (positive : Positive body)
    (h : History S N P G) (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (legal : Legal M h rho env) :
    Prefixed M rho env body (semanticLeast M rho env body) /\
      forall invariant, Prefixed M rho env body invariant ->
        forall args r, ((semanticLeast M rho env body).toFun args).predicate.toFun r ->
          (invariant.toFun args).predicate.toFun r :=
  .intro (positive.semanticLeastPrefixed h M rho env legal)
    (fun invariant closed args _ member => semanticLeastBelowPrefixed M rho env body invariant closed args member)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
