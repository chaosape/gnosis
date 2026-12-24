import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction.Evaluation
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction.Diagonal
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.System

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction
open Lucifer.Nominal.Sets
open Kernel.Predicate (Slot)
open Nested
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

/-- Each local coordinate solves its own recursion with the outer valuation
    held fixed. The sibling local coordinates do not affect that solution. -/
theorem innerProjection (M : Scoped.SupportedModel S N) (s : Specification S N P Q) (h : check s = true)
    (rho : ResourceValuation M P) {K} (j : Slot Q K) :
    (Resource.innerMap M (familyOperator M (joint s h))).toFun rho j =
      Kernel.Predicate.Definition.least M rho (s.localBody j) := by
  have eq := congrArg (fun v : ResourceValuation M Q => v j)
    (Resource.innerMapApply M (familyOperator M (joint s h)) rho)
  apply eq.trans
  apply diagonalLeast M _ (fun i => Kernel.Predicate.Definition.operator M rho (s.localBody i))
    (Resource.innerMonotone M _ (familyOperatorMonotone M _) rho)
    (fun i => Kernel.Predicate.Definition.operatorMonotone M rho (s.localBody i))
  intro v J i
  apply Map.ext
  funext env
  apply ResourceAction.Assertion.ext
  change (((familyOperator M (joint s h)).toFun (Slots.join rho v) (Slots.right P i)).toFun env).predicate.toFun = _
  rw [familyOperatorAgreement, joint, Slots.joinRight]
  exact (localEvaluation M s h rho v i env).trans
    (Kernel.Predicate.Definition.operatorAgreement M rho (s.localBody i) (v i) env).symm

/-- The source replacement has the expected meaning for every supported
    valuation, including those not denoted by any formula assignment. -/
theorem replacementMeaning (M : Scoped.SupportedModel S N) (s : Specification S N P Q) (rho : ResourceValuation M P) :
    @Eq (ResourceValuation M (P ++ Q)) (fun i => (replacement s i).meaning M rho)
      (Slots.join rho (fun j => Kernel.Predicate.Definition.least M rho (s.localBody j))) := by
  funext K i
  apply Slots.cases (X := fun i => (replacement s i).meaning M rho =
    Slots.join rho (fun j => Kernel.Predicate.Definition.least M rho (s.localBody j)) i) _ _ i
  . intro J j
    simp only [replacement, Slots.joinLeft]
    apply Map.ext
    funext env
    apply ResourceAction.Assertion.ext
    rw [Kernel.Predicate.Template.agreement]
    change ((rho j).toFun (substituteEnvironment M.toModel (Quantified.identitySubstitution J) env)).predicate.toFun = _
    rw [substitutionIdentity]
  . intro J j
    simp only [replacement, Slots.joinRight]
    apply Map.ext
    funext env
    apply ResourceAction.Assertion.ext
    rw [Kernel.Predicate.Template.agreement]
    change ((Kernel.Predicate.Definition.least M rho (s.localBody j)).toFun
      (substituteEnvironment M.toModel (Quantified.identitySubstitution J) env)).predicate.toFun = _
    rw [substitutionIdentity]

/-- Extraction changes the presentation of the nested operator, not its
    action on arbitrary supported outer valuations. -/
theorem outerOperatorAgreement (M : Scoped.SupportedModel S N) (s : Specification S N P Q) (h : check s = true) :
    Resource.outerOperator M (familyOperator M (joint s h)) = (source s h).operator M := by
  apply Map.ext
  funext rho K i
  apply Map.ext
  funext env
  apply ResourceAction.Assertion.ext
  have rhs := congrArg (fun v : ResourceValuation M P => ((v i).toFun env).predicate.toFun)
    ((source s h).operatorAgreement M rho)
  rw [rhs, Kernel.Predicate.Template.agreement]
  change (((familyOperator M (joint s h)).toFun
    (Slots.join rho ((Resource.innerMap M (familyOperator M (joint s h))).toFun rho)) (Slots.left Q i)).toFun env).predicate.toFun = _
  rw [familyOperatorAgreement, joint, Slots.joinLeft, lowerEvaluation]
  change (s.context i).interp M _ env = ((s.context i).bind (replacement s)).interp M rho env
  rw [Kernel.Predicate.Template.interpBind, replacementMeaning]
  have same : @Eq (ResourceValuation M Q) ((Resource.innerMap M (familyOperator M (joint s h))).toFun rho)
      (fun j => Kernel.Predicate.Definition.least M rho (s.localBody j)) := by
    funext J j
    exact innerProjection M s h rho j
  rw [same]

theorem resultMeaning (M : Scoped.SupportedModel S N) (s : Specification S N P Q) (h : check s = true) :
    @Eq (ResourceValuation M P) (assignmentMeaning M (result s h)) ((source s h).meaning M) := by
  have eq := outerMeaning M (joint s h)
  rw [outerOperatorAgreement] at eq
  exact eq

theorem compileMeaning (M : Scoped.SupportedModel S N) (s : Specification S N P Q) (a : Assignment S N P)
    (compiled : compile s = some (@a)) :
    exists h : check s = true, @Eq (ResourceValuation M P) (assignmentMeaning M a) ((source s h).meaning M) := by
  let .intro h eq := (compileSome s a).mp compiled
  exact .intro h (by rw [<- eq]; exact resultMeaning M s h)

/-- The semantic comparison uses equality of the expanded source equations,
    independently of the syntactic refinement/equivalence proof. -/
theorem equivalentMeaning (M : Scoped.SupportedModel S N) {R}
    (s : Specification S N P Q) (h : check s = true) (t : Specification S N P R) (k : check t = true)
    (same : forall {K} (i : Slot P K), (source s h).body i = (source t k).body i) :
    @Eq (ResourceValuation M P) (assignmentMeaning M (result s h)) (assignmentMeaning M (result t k)) := by
  rw [resultMeaning, resultMeaning]
  have eq : (source s h).operator M = (source t k).operator M := by
    apply Map.ext
    funext rho K i
    have left := congrArg (fun v : ResourceValuation M P => v i) ((source s h).operatorAgreement M rho)
    have right := congrArg (fun v : ResourceValuation M P => v i) ((source t k).operatorAgreement M rho)
    rw [left, right, same]
  unfold Kernel.Predicate.Family.System.meaning
  rw [eq]

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction
