import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.Resource
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Positive.SemanticLaws

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested
open Mutual.Nested
open Lucifer.Nominal.Sets
open Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)}
variable {P Q : List (List (Ty S.arity))}

def assignmentMeaning (M : Scoped.SupportedModel S N) (i : Assignment S N P) : ResourceValuation M P :=
  fun k => Formula.meaning M (i k)

/-- Body substitution respects semantic environments before any slot capture. -/
theorem evaluateSubstitution (M : Scoped.SupportedModel S N) {polarity R K L}
    (a : Pattern S N R polarity K) (q : ResourceValuation M R)
    (sigma : Substitution S K L) (env : Environment M.toModel L) :
    Pattern.evaluate M (fun j env => ((q j).toFun env).predicate.toFun) (a.substitute sigma) env =
    Pattern.evaluate M (fun j env => ((q j).toFun env).predicate.toFun) a (substituteEnvironment M.toModel sigma env) := by
  match a with
  | .recur k args => simp only [Pattern.substitute, Pattern.evaluate, substitutionCompose]
  | .fixed a => exact interpSubstitution M sigma env a
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [Pattern.substitute, Pattern.evaluate, evaluateSubstitution M a q sigma env, evaluateSubstitution M b q sigma env]
  | .bang b => simp only [Pattern.substitute, Pattern.evaluate, evaluateSubstitution M b q sigma env]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [Pattern.substitute, Pattern.evaluate, evaluateSubstitution M a q, substitutionLift]
termination_by structural a

theorem evaluateBind (M : Scoped.SupportedModel S N) {polarity R T K}
    (a : Pattern S N R polarity K) (c : {J : List (Ty S.arity)} -> Slot R J -> Body S N T J)
    (q : ResourceValuation M T) (env : Environment M.toModel K) :
    Pattern.evaluate M (fun j env => ((q j).toFun env).predicate.toFun) (a.bind c) env =
    Pattern.evaluate M (fun j env => Pattern.evaluate M (fun k env => ((q k).toFun env).predicate.toFun) (c j) env) a env := by
  match a with
  | .recur k args => exact evaluateSubstitution M (c k) q args env
  | .fixed a => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [Pattern.bind, Pattern.evaluate, evaluateBind M a c q env, evaluateBind M b c q env]
  | .bang b => simp only [Pattern.bind, Pattern.evaluate, evaluateBind M b c q env]
  | .all s a | .ex s a | .nabla s allowed a => simp only [Pattern.bind, Pattern.evaluate, evaluateBind M a c q]
termination_by structural a

/-- Capture has the intended semantics for every supported inner valuation,
    including valuations not represented by formulas. -/
theorem captureEvaluation (M : Scoped.SupportedModel S N) {K}
    (a : Body S N (P ++ Q) K) (i : Assignment S N P) (q : ResourceValuation M Q)
    (env : Environment M.toModel K) :
    Pattern.evaluate M (fun j env => ((q j).toFun env).predicate.toFun) (a.bind (capture i)) env =
    Pattern.evaluate M (fun j env => ((Slots.join (assignmentMeaning M i) q j).toFun env).predicate.toFun) a env := by
  rw [evaluateBind]
  have h : @Eq ({J : List (Ty S.arity)} -> Slot (P ++ Q) J -> Environment M.toModel J -> M.resources.pcm.Pred)
      (fun j env => Pattern.evaluate M (fun k env => ((q k).toFun env).predicate.toFun) (capture i j) env)
      (fun j env => ((Slots.join (assignmentMeaning M i) q j).toFun env).predicate.toFun) := by
    funext J j
    apply Slots.cases (X := fun j =>
      (fun env => Pattern.evaluate M (fun k env => ((q k).toFun env).predicate.toFun) (capture i j) env) =
      (fun env => ((Slots.join (assignmentMeaning M i) q j).toFun env).predicate.toFun)) _ _ j
    . intro J j
      funext env
      simp only [capture, Slots.joinLeft, Pattern.evaluate, assignmentMeaning, agreement]
    . intro J j
      funext env
      simp only [capture, Slots.joinRight, Pattern.evaluate, substitutionIdentity]
  rw [h]

theorem innerOperatorAgreement (M : Scoped.SupportedModel S N)
    (b : Family S N (P ++ Q)) (i : Assignment S N P) :
    familyOperator M (innerFamily b i) = Resource.innerOperator M (familyOperator M b) (assignmentMeaning M i) := by
  apply Map.ext
  funext q K k
  apply Map.ext
  funext env
  apply ResourceAction.Assertion.ext
  rw [familyOperatorAgreement]
  change Pattern.evaluate M (fun j env => ((q j).toFun env).predicate.toFun)
    ((b (Slots.right P k)).bind (capture i)) env =
      (((familyOperator M b).toFun (Slots.join (assignmentMeaning M i) q) (Slots.right P k)).toFun env).predicate.toFun
  rw [captureEvaluation, familyOperatorAgreement]

theorem definitionMeaning (M : Scoped.SupportedModel S N) {R} (b : Family S N R) :
    @Eq (ResourceValuation M R) (assignmentMeaning M (definition b)) (familyLeast M b) := by
  funext K k
  apply Map.ext
  funext env
  apply ResourceAction.Assertion.ext
  rw [assignmentMeaning, agreement]
  change ((familyLeast M b k).toFun (substituteEnvironment M.toModel (Quantified.identitySubstitution K) env)).predicate.toFun = _
  rw [substitutionIdentity]

theorem innerMeaning (M : Scoped.SupportedModel S N)
    (b : Family S N (P ++ Q)) (i : Assignment S N P) :
    @Eq (ResourceValuation M Q) (assignmentMeaning M (inner b i))
      ((Resource.innerMap M (familyOperator M b)).toFun (assignmentMeaning M i)) := by
  change @Eq (ResourceValuation M Q) (assignmentMeaning M (definition (innerFamily b i))) _
  rw [definitionMeaning, Resource.innerMapApply]
  unfold familyLeast
  rw [innerOperatorAgreement]

theorem outerMeaning (M : Scoped.SupportedModel S N) (b : Family S N (P ++ Q)) :
    @Eq (ResourceValuation M P) (assignmentMeaning M (outer b))
      (Kernel.Predicate.Family.least M (Resource.outerOperator M (familyOperator M b))) := by
  funext K k
  have h := congrArg (fun p : ResourceValuation M (P ++ Q) => p (Slots.left Q k))
    (Resource.decomposition M (familyOperator M b) (familyOperatorMonotone M b))
  have meanings := congrArg (fun p : ResourceValuation M (P ++ Q) => p (Slots.left Q k)) (definitionMeaning M b)
  exact meanings.trans (by simpa only [Resource.nestedLeast, Slots.joinLeft, familyLeast] using h)

/-- Semantic agreement of the syntactic Bekic pair. This follows directly
    from least fixed points, without syntactic soundness or cut elimination. -/
theorem jointInnerMeaning (M : Scoped.SupportedModel S N) (b : Family S N (P ++ Q)) :
    @Eq (ResourceValuation M Q) (assignmentMeaning M (jointInner b))
      (assignmentMeaning M (inner b (outer b))) := by
  rw [innerMeaning, outerMeaning]
  funext K k
  have h := congrArg (fun p : ResourceValuation M (P ++ Q) => p (Slots.right P k))
    (Resource.decomposition M (familyOperator M b) (familyOperatorMonotone M b))
  have meanings := congrArg (fun p : ResourceValuation M (P ++ Q) => p (Slots.right P k)) (definitionMeaning M b)
  exact meanings.trans (by simpa only [Resource.nestedLeast, Slots.joinRight, familyLeast] using h)

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested
