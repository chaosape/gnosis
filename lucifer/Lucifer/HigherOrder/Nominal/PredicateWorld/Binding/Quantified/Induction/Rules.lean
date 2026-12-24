import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.FixedPoint

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
variable {S : Signature} {N : List (Ty S.arity)} {P G K} {h : History S N P G}

/-- Closure may depend on the explicit reusable specification context. No
    linear assumption is silently promoted or copied into an induction step. -/
theorem inductionUnder (body : Operator S N P G K) (value : Formula S N P (K ++ G))
    {d : Context S N P G} (reuse : Reusable d)
    (closed : CutFree (Binding.History.arguments K h)
      (d.map (Formula.substitute (captureArguments K G)) ++ [fill body value]) value)
    (args : Substitution S K G) : CutFree h (d ++ [leastAt body args]) (value.openArguments args) := by
  have step : CutFree h d (obligation body value) := by
    apply allArgumentsRight K
    apply Derives.lolliR
    exact .exchange List.perm_append_comm closed
  exact cutAdmissible (.promote reuse step) (eliminateWithStep body value args)

theorem Positive.foldRight {body : Operator S N P G K} (positive : Positive body)
    (args : Substitution S K G) {g : Context S N P G}
    (p : CutFree h g ((fill body (least body)).openArguments args)) :
    CutFree h g (leastAt body args) := by
  have result := cutAdmissible p (positive.constructor h args)
  simpa only [List.append_nil] using result

/-- The selected inductive assumption is consumed once; the continuation keeps
    its exact remaining context, including any other inductive assumptions. -/
theorem inductionLeft (body : Operator S N P G K) (value : Formula S N P (K ++ G))
    {d : Context S N P G} (reuse : Reusable d)
    (closed : CutFree (Binding.History.arguments K h)
      (d.map (Formula.substitute (captureArguments K G)) ++ [fill body value]) value)
    (args : Substitution S K G) {g : Context S N P G} {c : Formula S N P G}
    (continuation : CutFree h (value.openArguments args :: g) c) :
    CutFree h (d ++ leastAt body args :: g) c := by
  have result := cutAdmissible (inductionUnder body value reuse closed args) continuation
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using result

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
