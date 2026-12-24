import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Positive

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Lucifer.HigherOrder.Quantified (composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G K}

theorem leastSubstitute {H} (body : Operator S N P G K) (sigma : Substitution S G H) :
    (least body).substitute (underArguments K sigma) = least (body.substitute (underArguments K sigma)) := by
  unfold least
  rw [leastAtSubstitute, Formula.substituteComposition, Formula.substituteComposition,
    underComposition, underComposition, captureUnder]
  have formal : @Eq (Substitution S K (K ++ H))
      (composeSubstitution (formalArguments K G) (underArguments K sigma)) (formalArguments K H) := by
    funext s v
    exact underFormal sigma v
  rw [formal]

theorem Positive.constructorTemplate {body : Operator S N P G K} (positive : Positive body)
    (h : History S N P G) :
    CutFree (Binding.History.arguments K h) [fill body (least body)] (least body) := by
  have result := Positive.constructor (positive.substitute (underArguments K (captureArguments K G)))
    (Binding.History.arguments K h) (formalArguments K G)
  rw [<- leastSubstitute, <- fillSubstitute, Formula.openRaised] at result
  exact result

/-- Unfolding follows from constructor closure, monotonicity and induction.
    Both directions preserve one occurrence of the inductive resource. -/
theorem Positive.unfold {body : Operator S N P G K} (positive : Positive body)
    (h : History S N P G) (args : Substitution S K G) :
    CutFree h [leastAt body args] ((fill body (least body)).openArguments args) := by
  have closed : CutFree (Binding.History.arguments K h)
      [fill body (fill body (least body))] (fill body (least body)) :=
    positive.maps h _ _ [] Reusable.nil (positive.constructorTemplate h)
  exact induction body (fill body (least body)) closed args

theorem Positive.unfoldTemplate {body : Operator S N P G K} (positive : Positive body)
    (h : History S N P G) :
    CutFree (Binding.History.arguments K h) [least body] (fill body (least body)) := by
  have result := Positive.unfold (positive.substitute (underArguments K (captureArguments K G)))
    (Binding.History.arguments K h) (formalArguments K G)
  rw [<- leastSubstitute, <- fillSubstitute, Formula.openRaised] at result
  exact result

theorem Positive.fixedPoint {body : Operator S N P G K} (positive : Positive body)
    (h : History S N P G) (args : Substitution S K G) :
    CutFree h [(fill body (least body)).openArguments args] (leastAt body args) /\
      CutFree h [leastAt body args] ((fill body (least body)).openArguments args) :=
  .intro (positive.constructor h args) (positive.unfold h args)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
