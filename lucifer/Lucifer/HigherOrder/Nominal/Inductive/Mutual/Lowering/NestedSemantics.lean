import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedSyntax
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedEvaluation
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.SingletonOperator
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.System

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedRoot
open Lucifer.Nominal.Sets
open Kernel.Predicate (Slot)
open Nested
variable {S : Signature} {N K J : List (Ty S.arity)}

/-- The auxiliary inner coordinate is exactly the source's local least
    fixed point, for every supported outer valuation. -/
theorem innerProjection (M : Scoped.SupportedModel S N) (b : Kernel.Predicate.Definition S N [K] J J)
    (h : acceptedBody b = true) (args : Substitution S J K) (rho : ResourceValuation M [K]) :
    (Resource.innerMap M (familyOperator M (joint b h args))).toFun rho .here = Kernel.Predicate.Definition.least M rho b := by
  have eq := congrArg (fun v : ResourceValuation M [J] => v .here) (Resource.innerMapApply M (familyOperator M (joint b h args)) rho)
  apply eq.trans
  apply singletonOperator M _ (Kernel.Predicate.Definition.operator M rho b)
    (Resource.innerMonotone M _ (familyOperatorMonotone M _) rho) (Kernel.Predicate.Definition.operatorMonotone M rho b)
  intro v
  apply Map.ext
  funext env
  apply ResourceAction.Assertion.ext
  change (((familyOperator M (joint b h args)).toFun (Slots.join rho v) (.there .here)).toFun env).predicate.toFun = _
  rw [familyOperatorAgreement, jointRight]
  exact (lowerBodyEvaluation M b h rho v env).trans (Kernel.Predicate.Definition.operatorAgreement M rho b (v .here) env).symm

/-- The nested outer operator is the source specification's operator, not
    merely an operator with the same behavior at syntactic invariants. -/
theorem outerOperatorAgreement (M : Scoped.SupportedModel S N) (b : Kernel.Predicate.Definition S N [K] J J)
    (h : acceptedBody b = true) (args : Substitution S J K) :
    Resource.outerOperator M (familyOperator M (joint b h args)) = (source b h args).operator M := by
  apply Map.ext
  funext rho L i
  cases i with
  | here =>
    apply Map.ext
    funext env
    apply ResourceAction.Assertion.ext
    have rhs := congrArg (fun v : ResourceValuation M [K] => ((v .here).toFun env).predicate.toFun)
      ((source b h args).operatorAgreement M rho)
    rw [rhs, Kernel.Predicate.Template.agreement]
    change (((familyOperator M (joint b h args)).toFun
      (Slots.join rho ((Resource.innerMap M (familyOperator M (joint b h args))).toFun rho)) .here).toFun env).predicate.toFun = _
    rw [familyOperatorAgreement, jointLeft]
    change (((Resource.innerMap M (familyOperator M (joint b h args))).toFun rho .here).toFun
      (substituteEnvironment M.toModel args env)).predicate.toFun = _
    rw [innerProjection M b h args rho]
    rfl
  | there j => nomatch j

/-- Semantic correctness of the lifted dependent local fixed point follows
    from supported Bekic decomposition and operator equality. -/
theorem resultMeaning (M : Scoped.SupportedModel S N) (b : Kernel.Predicate.Definition S N [K] J J)
    (h : acceptedBody b = true) (args : Substitution S J K) :
    Formula.meaning M (result b h args) = (source b h args).meaning M .here := by
  have eq := congrArg (fun v : ResourceValuation M [K] => v .here)
    (Nested.outerMeaning M (P := [K]) (Q := [J]) (joint b h args))
  rw [outerOperatorAgreement] at eq
  exact eq

theorem compileMeaning (M : Scoped.SupportedModel S N) (b : Kernel.Predicate.Definition S N [K] J J)
    (args : Substitution S J K) (a : Formula S N K) (compiled : compile b args = some a) :
    exists h : acceptedBody b = true, Formula.meaning M a = (source b h args).meaning M .here := by
  let .intro h eq := (compileSome b args a).mp compiled
  subst a
  exact .intro h (resultMeaning M b h args)

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedRoot
