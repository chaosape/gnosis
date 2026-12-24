import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent.Source
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent.Semantics
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.System

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
open Lucifer.Nominal.Sets
open Kernel.Predicate (Slot)
open Nested
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

theorem replacementMeaningOf (M : Scoped.SupportedModel S N)
    (a : {K : List (Ty S.arity)} -> Slot Q K -> Kernel.Predicate.Template S N P K)
    (rho : ResourceValuation M P) (eta : ResourceValuation M Q)
    (eq : forall {K} (i : Slot Q K), (a i).meaning M rho = eta i) :
    @Eq (ResourceValuation M (P ++ Q)) (fun i => (replacementOf a i).meaning M rho) (Slots.join rho eta) := by
  funext K i
  apply Slots.cases (X := fun i => (replacementOf a i).meaning M rho = Slots.join rho eta i) _ _ i
  . intro J j
    simp only [replacementOf, Slots.joinLeft]
    apply Map.ext
    funext env
    apply ResourceAction.Assertion.ext
    rw [Kernel.Predicate.Template.agreement]
    change ((rho j).toFun (substituteEnvironment M.toModel (Quantified.identitySubstitution J) env)).predicate.toFun = _
    rw [substitutionIdentity]
  . intro J j
    simpa only [replacementOf, Slots.joinRight] using eq j

theorem templatesMeaning (M : Scoped.SupportedModel S N) (c : Chain S N P Q) (rho : ResourceValuation M P) {K} (i : Slot Q K) :
    (templates c i).meaning M rho = meaning M c rho i := by
  induction c generalizing K with
  | nil => nomatch i
  | cons tail b h ih =>
    cases i with
    | here =>
      change ((Kernel.Predicate.Template.mu b (Quantified.identitySubstitution _)).bind (replacementOf (templates tail))).meaning M rho = _
      rw [Kernel.Predicate.Template.meaningBind, replacementMeaningOf M _ rho (meaning M tail rho) (fun j => ih j)]
      apply Map.ext
      funext env
      apply ResourceAction.Assertion.ext
      rw [Kernel.Predicate.Template.agreement]
      change ((Kernel.Predicate.Definition.least M (Slots.join rho (meaning M tail rho)) b).toFun
        (substituteEnvironment M.toModel (Quantified.identitySubstitution _) env)).predicate.toFun = _
      rw [substitutionIdentity]
      rfl
    | there i => exact ih i

theorem targetInnerMeaning (M : Scoped.SupportedModel S N) (s : Specification S N P Q) (h : check s = true) (rho : ResourceValuation M P) :
    @Eq (ResourceValuation M Q) ((Resource.innerMap M (familyOperator M (target s h))).toFun rho) (meaning M s.chain rho) := by
  have eq : Resource.innerOperator M (familyOperator M (target s h)) rho =
      Resource.innerOperator M (familyOperator M (joint s.chain)) rho := by
    apply Map.ext
    funext eta K i
    apply Map.ext
    funext env
    apply ResourceAction.Assertion.ext
    change (((familyOperator M (target s h)).toFun (Slots.join rho eta) (Slots.right P i)).toFun env).predicate.toFun =
      (((familyOperator M (joint s.chain)).toFun (Slots.join rho eta) (Slots.right P i)).toFun env).predicate.toFun
    simp only [familyOperatorAgreement, target, joint, Slots.joinRight]
  have base := innerMeaning M s.chain rho
  rw [Resource.innerMapApply] at base
  rw [Resource.innerMapApply, eq]
  exact base

theorem outerOperatorAgreement (M : Scoped.SupportedModel S N) (s : Specification S N P Q) (h : check s = true) :
    Resource.outerOperator M (familyOperator M (target s h)) = (source s h).operator M := by
  apply Map.ext
  funext rho K i
  apply Map.ext
  funext env
  apply ResourceAction.Assertion.ext
  have rhs := congrArg (fun v : ResourceValuation M P => ((v i).toFun env).predicate.toFun) ((source s h).operatorAgreement M rho)
  rw [rhs, Kernel.Predicate.Template.agreement]
  change (((familyOperator M (target s h)).toFun
    (Slots.join rho ((Resource.innerMap M (familyOperator M (target s h))).toFun rho)) (Slots.left Q i)).toFun env).predicate.toFun = _
  rw [familyOperatorAgreement, target, Slots.joinLeft, lowerEvaluation]
  change (s.context i).interp M _ env = ((s.context i).bind (replacementOf (templates s.chain))).interp M rho env
  rw [Kernel.Predicate.Template.interpBind, replacementMeaningOf M _ rho (meaning M s.chain rho) (templatesMeaning M s.chain rho), targetInnerMeaning]

theorem resultMeaning (M : Scoped.SupportedModel S N) (s : Specification S N P Q) (h : check s = true) :
    @Eq (ResourceValuation M P) (assignmentMeaning M (result s h)) ((source s h).meaning M) := by
  have eq := outerMeaning M (target s h)
  rw [outerOperatorAgreement] at eq
  exact eq

theorem compileMeaning (M : Scoped.SupportedModel S N) (s : Specification S N P Q) (a : Assignment S N P)
    (compiled : compile s = some (@a)) :
    exists h : check s = true, @Eq (ResourceValuation M P) (assignmentMeaning M a) ((source s h).meaning M) := by
  let .intro h eq := (compileSome s a).mp compiled
  exact .intro h (by rw [<- eq]; exact resultMeaning M s h)

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
