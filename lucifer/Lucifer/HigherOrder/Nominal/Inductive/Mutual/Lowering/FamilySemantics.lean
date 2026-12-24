import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Family
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Semantics
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.System

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering
open Lucifer.Nominal.Sets
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

theorem lowerFamilyOperator (M : Scoped.SupportedModel S N)
    (f : Kernel.Predicate.Family.System S N P) (h : checkFamily f = true) :
    familyOperator M (lowerFamily f h) = f.operator M := by
  apply Map.ext
  funext rho K i
  apply Map.ext
  funext env
  apply ResourceAction.Assertion.ext
  rw [familyOperatorAgreement]
  have source := congrArg (fun v : ResourceValuation M P => ((v i).toFun env).predicate.toFun) (f.operatorAgreement M rho)
  rw [source, Kernel.Predicate.Template.agreement]
  exact lowerEvaluation M (f.body i) _ rho env

/-- Compilation preserves the specified least fixed point in every supported
    resource model, not just fold/unfold validity at represented assignments. -/
theorem lowerFamilyMeaning (M : Scoped.SupportedModel S N)
    (f : Kernel.Predicate.Family.System S N P) (h : checkFamily f = true) :
    @Eq (ResourceValuation M P) (familyLeast M (lowerFamily f h)) (f.meaning M) := by
  unfold familyLeast Kernel.Predicate.Family.System.meaning
  rw [lowerFamilyOperator]

theorem compileFamilyMeaning (M : Scoped.SupportedModel S N)
    (f : Kernel.Predicate.Family.System S N P) (b : Family S N P) (compiled : compileFamily f = some (@b)) :
    @Eq (ResourceValuation M P) (familyLeast M b) (f.meaning M) := by
  let .intro h eq := (compileFamilySome f b).mp compiled
  rw [<- eq]
  exact lowerFamilyMeaning M f h

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering
