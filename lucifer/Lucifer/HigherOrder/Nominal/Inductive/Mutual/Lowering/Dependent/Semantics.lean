import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent.Evaluation

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
open Kernel.Predicate (Slot)
open Nested
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

/-- Source semantics is sequential least fixed points. The newest local
    operator is evaluated at the already solved earlier local valuations. -/
def meaning (M : Scoped.SupportedModel S N) : {Q : List (List (Ty S.arity))} ->
    Chain S N P Q -> ResourceValuation M P -> ResourceValuation M Q
  | _, .nil, _ => fun i => nomatch i
  | _, .cons tail b _, rho => cons (Kernel.Predicate.Definition.least M (Slots.join rho (meaning M tail rho)) b) (meaning M tail rho)

theorem semanticFold (M : Scoped.SupportedModel S N) (c : Chain S N P Q) (rho : ResourceValuation M P)
    {K} (i : Slot Q K) (env : Environment M.toModel K) (r : M.resources.pcm.Resource)
    (input : Body.evaluate M (fun j e => ((Slots.join rho (meaning M c rho) j).toFun e).predicate.toFun) (bodies c i) env r) :
    ((meaning M c rho i).toFun env).predicate.toFun r := by
  induction c with
  | nil => nomatch i
  | cons tail b h ih =>
    cases i with
    | here =>
      rw [headEvaluation] at input
      change Kernel.Predicate.Definition.evaluate M (Slots.join rho (meaning M tail rho))
        (fun e => ((Kernel.Predicate.Definition.least M (Slots.join rho (meaning M tail rho)) b).toFun e).predicate.toFun) b env r at input
      rw [<- Kernel.Predicate.Definition.operatorAgreement, Kernel.Predicate.Definition.leastFixed] at input
      exact input
    | there i =>
      rw [tailEvaluation] at input
      exact ih i input

/-- A pre-fixed valuation for the flattened graph bounds all sequential
    local least points. This induction is entirely semantic. -/
theorem semanticLeast (M : Scoped.SupportedModel S N) (c : Chain S N P Q) (rho : ResourceValuation M P) (eta : ResourceValuation M Q)
    (steps : forall {K} (i : Slot Q K) env r,
      Body.evaluate M (fun j e => ((Slots.join rho eta j).toFun e).predicate.toFun) (bodies c i) env r ->
      ((eta i).toFun env).predicate.toFun r) : Kernel.Predicate.Family.Below M (meaning M c rho) eta := by
  induction c with
  | nil => intro K i; nomatch i
  | cons tail b h ih =>
    have tailSteps := fun {J} (j : Slot _ J) env r input => by
      apply steps (.there j) env r
      rw [tailEvaluation]
      exact input
    have tailIH : Kernel.Predicate.Family.Below M (meaning M tail rho) (fun j => eta (.there j)) :=
      ih (fun j => eta (.there j)) tailSteps
    intro K i
    cases i with
    | here =>
      apply Kernel.Predicate.Definition.leastInduction
      intro env r input
      have related : Kernel.Predicate.Family.Below M
          (Slots.join rho (cons (eta .here) (meaning M tail rho))) (Slots.join rho eta) := by
        apply Slots.cases
        . intro J j
          simp only [Slots.joinLeft]
          exact fun _ _ h => h
        . intro J j
          simp only [Slots.joinRight]
          cases j with
          | here => exact fun _ _ h => h
          | there j => exact tailIH j
      have atHead : Body.evaluate M
          (fun j e => ((Slots.join rho (cons (eta .here) (meaning M tail rho)) j).toFun e).predicate.toFun)
          (bodies (.cons tail b h) .here) env r := by
        rw [headEvaluation]
        exact input
      exact steps .here env r (Body.evaluateMonotone M (bodies (.cons tail b h) .here) related env r atHead)
    | there i => exact tailIH i

/-- Flattened simultaneous recursion and sequential dependent recursion have
    equal least meanings at arbitrary supported outer valuations. -/
theorem innerMeaning (M : Scoped.SupportedModel S N) (c : Chain S N P Q) (rho : ResourceValuation M P) :
    @Eq (ResourceValuation M Q) ((Resource.innerMap M (familyOperator M (joint c))).toFun rho) (meaning M c rho) := by
  rw [Resource.innerMapApply]
  apply Kernel.Predicate.Family.belowAntisymm M
  . apply Kernel.Predicate.Family.leastInduction
    intro K i env r input
    change (((familyOperator M (joint c)).toFun (Slots.join rho (meaning M c rho)) (Slots.right P i)).toFun env).predicate.toFun r at input
    rw [familyOperatorAgreement, joint, Slots.joinRight] at input
    exact semanticFold M c rho i env r input
  . apply semanticLeast
    intro K i env r input
    have eq := congrArg (fun v : ResourceValuation M Q => ((v i).toFun env).predicate.toFun)
      (Kernel.Predicate.Family.leastFixed M (Resource.innerOperator M (familyOperator M (joint c)) rho)
        (Resource.innerMonotone M _ (familyOperatorMonotone M _) rho))
    apply (congrArg (fun p => p r) eq).mp
    change (((familyOperator M (joint c)).toFun (Slots.join rho _) (Slots.right P i)).toFun env).predicate.toFun r
    rw [familyOperatorAgreement, joint, Slots.joinRight]
    exact input

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
