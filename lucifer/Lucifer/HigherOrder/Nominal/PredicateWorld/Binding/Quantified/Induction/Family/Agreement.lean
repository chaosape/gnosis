import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.FixedPoint
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Semantics
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Agreement

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
open Inductive.Kernel.Predicate (Slot Valuation)
open Inductive.Mutual.Nested
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P : List (List (Ty S.arity))} {G K : List (Ty S.arity)}

/-- Fixed-point agreement uses independent core soundness on derived family
    rules. The independent minimality theorem has no such proof dependency. -/
theorem Positive.semanticFixedPoint {b : Bodies S N R P G} (positive : Positive b)
    (h : History S N P G) (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (legal : Legal M h rho env)
    (i : Slot R K) (args : Environment M.toModel K) (r) :
    ((semanticLeast M rho env b i).toFun args).predicate.toFun r <->
      (b i).interp M (Slots.join (semanticLeast M rho env b) rho) (joinEnvironment M K G args env) r := by
  have fold := soundness (Positive.constructorTemplate positive h i) M rho (joinEnvironment M K G args env)
    (legalArguments M h rho env legal K args) r
  have unfold := soundness (Positive.unfoldTemplate positive h i) M rho (joinEnvironment M K G args env)
    (legalArguments M h rho env legal K args) r
  rw [interpContextSingleton] at fold unfold
  simp only [Quantified.interp] at fold unfold
  rw [fillMeaning] at fold unfold
  change ((((least b i).abstract M).toFun (rho,env)).toFun args).predicate.toFun r <-> _
  rw [Formula.abstractMeaning]
  exact .intro unfold fold

theorem Positive.semanticLeastPrefixed {b : Bodies S N R P G} (positive : Positive b)
    (h : History S N P G) (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (legal : Legal M h rho env) :
    Prefixed M rho env b (semanticLeast M rho env b) :=
  fun i args r member => (Positive.semanticFixedPoint positive h M rho env legal i args r).mpr member

theorem Positive.semanticLeastness {b : Bodies S N R P G} (positive : Positive b)
    (h : History S N P G) (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (legal : Legal M h rho env) :
    Prefixed M rho env b (semanticLeast M rho env b) /\
      forall values, Prefixed M rho env b values ->
        forall {K} (i : Slot R K) args r, ((semanticLeast M rho env b i).toFun args).predicate.toFun r ->
          ((values i).toFun args).predicate.toFun r :=
  .intro (Positive.semanticLeastPrefixed positive h M rho env legal)
    (fun values closed _ i args _ member => semanticLeastBelowPrefixed M rho env b values closed i args member)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
