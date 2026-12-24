import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Positive

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Inductive.Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)} {P G K}

/-- Exact syntactic variance checking. Predicate binders introduce an inactive
    slot, so bound predicates may occur at either sign without hiding a free
    recursive occurrence. -/
def checkVariance {P G} (mask : Mask P) (sign : Bool) (a : Formula S N P G) : Bool :=
  match a with
  | .fixed _ => true
  | .pred i _ => !mask i || sign
  | .tensor a b | .conj a b | .plus a b => checkVariance mask sign a && checkVariance mask sign b
  | .lolli a b => checkVariance mask (!sign) a && checkVariance mask sign b
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => checkVariance mask sign a
  | .allPred K a | .exPred K a => checkVariance (extendMask K mask) sign a

theorem checkVarianceSound {P G} (mask : Mask P) (sign : Bool) (a : Formula S N P G)
    (accepted : checkVariance mask sign a = true) : Variance mask sign a := by
  match a with
  | .fixed a => exact .fixed a
  | .pred i args =>
    cases hm : mask i with
    | false => exact .inactive i args hm
    | true =>
      have hs : sign = true := by simpa only [checkVariance, hm, Bool.not_true, Bool.false_or] using accepted
      subst sign
      exact .active i args hm
  | .tensor a b =>
    let .intro ha hb := Bool.and_eq_true_iff.mp accepted
    exact .tensor (checkVarianceSound mask sign a ha) (checkVarianceSound mask sign b hb)
  | .lolli a b =>
    let .intro ha hb := Bool.and_eq_true_iff.mp accepted
    exact .lolli (checkVarianceSound mask (!sign) a ha) (checkVarianceSound mask sign b hb)
  | .conj a b =>
    let .intro ha hb := Bool.and_eq_true_iff.mp accepted
    exact .conj (checkVarianceSound mask sign a ha) (checkVarianceSound mask sign b hb)
  | .plus a b =>
    let .intro ha hb := Bool.and_eq_true_iff.mp accepted
    exact .plus (checkVarianceSound mask sign a ha) (checkVarianceSound mask sign b hb)
  | .bang a => exact .bang (checkVarianceSound mask sign a accepted)
  | .all s a => exact .all (checkVarianceSound mask sign a accepted)
  | .ex s a => exact .ex (checkVarianceSound mask sign a accepted)
  | .nabla s allowed a => exact .nabla allowed (checkVarianceSound mask sign a accepted)
  | .allPred K a => exact .allPred (checkVarianceSound (extendMask K mask) sign a accepted)
  | .exPred K a => exact .exPred (checkVarianceSound (extendMask K mask) sign a accepted)
termination_by structural a

theorem Variance.checked {P G mask sign a} (v : Variance (S := S) (N := N) (P := P) (G := G) mask sign a) :
    checkVariance mask sign a = true := by
  induction v with
  | fixed a => rfl
  | inactive i args h => simp only [checkVariance, h, Bool.not_false, Bool.true_or]
  | active i args h => simp only [checkVariance, Bool.or_true]
  | tensor _ _ ha hb | lolli _ _ ha hb | conj _ _ ha hb | plus _ _ ha hb =>
    exact Bool.and_eq_true_iff.mpr (.intro ha hb)
  | bang _ h | all _ h | ex _ h | nabla _ _ h | allPred _ h | exPred _ h => exact h

theorem checkVarianceExact (mask : Mask P) (sign : Bool) (a : Formula S N P G) :
    checkVariance mask sign a = true <-> Variance mask sign a :=
  .intro (checkVarianceSound mask sign a) Variance.checked

theorem checkVarianceRejected (mask : Mask P) (sign : Bool) (a : Formula S N P G) :
    checkVariance mask sign a = false <-> Not (Variance mask sign a) := by
  rw [<- checkVarianceExact]
  cases checkVariance mask sign a <;> simp

/-- Substitution cannot change predicate-occurrence polarity. -/
theorem checkVarianceSubstitute {P G} (mask : Mask P) (sign : Bool) (a : Formula S N P G)
    {H} (sigma : Substitution S G H) :
    checkVariance mask sign (a.substitute sigma) = checkVariance mask sign a := by
  match a with
  | .fixed _ | .pred _ _ => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [Formula.substitute, checkVariance, checkVarianceSubstitute]
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a | .allPred _ a | .exPred _ a =>
    simp only [Formula.substitute, checkVariance, checkVarianceSubstitute]
termination_by structural a

/-- Renaming preserves the check when it preserves which slots are recursive. -/
theorem checkVarianceRename {P G} (a : Formula S N P G) {Q} (rho : Renaming P Q)
    (mask : Mask P) (target : Mask Q) (sign : Bool)
    (respects : forall {K} (i : Slot P K), target (rho i) = mask i) :
    checkVariance target sign (a.rename rho) = checkVariance mask sign a := by
  induction a generalizing Q sign with
  | fixed a => rfl
  | pred i args => simp only [Formula.rename, checkVariance, respects]
  | tensor a b ia ib | lolli a b ia ib | conj a b ia ib | plus a b ia ib =>
    simp only [Formula.rename, checkVariance, ia rho mask target _ respects, ib rho mask target _ respects]
  | bang a ia | all s a ia | ex s a ia | nabla s allowed a ia => exact ia rho mask target sign respects
  | allPred K a ia | exPred K a ia =>
    apply ia (liftRenaming K rho) (extendMask K mask) (extendMask K target) sign
    intro J i
    cases i with
    | here => rfl
    | there i => exact respects i

theorem checkAllArguments (mask : Mask P) (sign : Bool) (K : List (Ty S.arity))
    (a : Formula S N P (K ++ G)) : checkVariance mask sign (allArguments K a) = checkVariance mask sign a := by
  induction K with
  | nil => rfl
  | cons s K ih => exact ih (.all s a)

/-- The two implication domains in the encoding preserve captured polarity. -/
theorem checkLeastAt (mask : Mask P) (sign : Bool) (b : Operator S N P G K) (args : Substitution S K G) :
    checkVariance mask sign (leastAt b args) = checkVariance (extendMask K mask) sign b := by
  simp only [leastAt, step, checkVariance, checkAllArguments, extendMask, Bool.not_false, Bool.true_or,
    Bool.and_true, Bool.not_not]

def checkPositive (b : Operator S N P G K) : Bool := checkVariance recursiveMask true b

theorem checkPositiveExact (b : Operator S N P G K) : checkPositive b = true <-> Positive b :=
  checkVarianceExact recursiveMask true b

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
