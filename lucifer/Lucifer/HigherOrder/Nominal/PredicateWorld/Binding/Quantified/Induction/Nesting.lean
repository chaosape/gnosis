import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.FixedPoint

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
variable {S : Signature} {N : List (Ty S.arity)} {P G K}

theorem Variance.allArguments {mask : Mask P} {sign} (K : List (Ty S.arity))
    {a : Formula S N P (K ++ G)} (v : @Variance S N P (K ++ G) @mask sign a) :
    @Variance S N P G @mask sign (allArguments K a) := by
  induction K with
  | nil => exact v
  | cons s K ih => exact ih (.all v)

/-- Encoded least predicates preserve the variance of their captured parameters.
    The locally bound invariant is inactive in this parameter analysis. This
    permits arbitrarily nested definitions without closing outer captures. -/
theorem Variance.leastAt {mask : Mask P} {sign} {body : Operator S N P G K}
    (v : Variance (extendMask K mask) sign body) (args : Substitution S K G) :
    Variance mask sign (leastAt body args) := by
  apply Variance.allPred
  apply Variance.lolli
  . apply Variance.bang
    apply Variance.allArguments
    apply Variance.lolli
    . simpa only [Bool.not_not] using v
    . exact .inactive _ _ rfl
  . exact .inactive _ _ rfl

theorem Variance.least {mask : Mask P} {sign} {body : Operator S N P G K}
    (v : Variance (extendMask K mask) sign body) : Variance mask sign (least body) :=
  (v.substitute (underArguments K (captureArguments K G))).leastAt (formalArguments K G)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
