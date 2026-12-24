import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Check
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Agreement

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
open Inductive.Kernel.Predicate (Slot Valuation)
variable {S : Signature} {N : List (Ty S.arity)} {R P G K}

theorem compiledMeaning (b : Bodies S N R P G) (a : Replacement S N R P G) (compiled : compile b = some (@a))
    (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G) :
    @Eq (Valuation M R) (Replacement.valuation M a rho env) (semanticLeast M rho env b) := by
  exact (congrArg (fun f : Replacement S N R P G => (Replacement.valuation M f rho env : Valuation M R))
    ((compileSome b a).mp compiled).2).symm

/-- Checked compilation produces a least prefixed family in the supported
    resource semantics, with the original mixed-world legality condition. -/
theorem compiledLeastness (b : Bodies S N R P G) (a : Replacement S N R P G) (compiled : compile b = some (@a))
    (h : History S N P G) (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (legal : Legal M h rho env) :
    Prefixed M rho env b (Replacement.valuation M a rho env) /\
      forall values, Prefixed M rho env b values ->
        forall {K} (i : Slot R K) args r, (((Replacement.valuation M a rho env) i).toFun args).predicate.toFun r ->
          ((values i).toFun args).predicate.toFun r := by
  have same := compiledMeaning b a compiled M rho env
  constructor
  . rw [same]
    exact Positive.semanticLeastPrefixed ((compileSome b a).mp compiled).1 h M rho env legal
  . intro values closed K i args r member
    have atSlot := congrArg (fun v : Valuation M R => v i) same
    rw [atSlot] at member
    exact semanticLeastBelowPrefixed M rho env b values closed i args member

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
