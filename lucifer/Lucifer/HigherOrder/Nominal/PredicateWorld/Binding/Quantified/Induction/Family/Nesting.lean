import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.FixedPoint

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
open Inductive.Kernel.Predicate (Slot)
open Inductive.Mutual.Nested
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P : List (List (Ty S.arity))} {G K : List (Ty S.arity)}

def blockMask (R : List (List (Ty S.arity))) (mask : Mask P) : Mask (R ++ P) :=
  match R with | [] => mask | K :: R => extendMask K (blockMask R mask)

theorem blockMaskLeft (R : List (List (Ty S.arity))) (mask : Mask P) (i : Slot R K) :
    blockMask R mask (Slots.left P i) = false := by
  induction i with
  | here => rfl
  | there i ih => exact ih

theorem allPredicatesVariance (R) {mask : Mask P} {sign} {a : Formula S N (R ++ P) G}
    (v : Variance (blockMask R mask) sign a) : Variance mask sign (allPredicates R a) := by
  induction R with
  | nil => exact v
  | cons K R ih => exact ih (.allPred v)

theorem bundleVariance (R) {mask : Mask P} {sign}
    (f : {K : List (Ty S.arity)} -> Slot R K -> Formula S N P G)
    (v : forall {K} (i : Slot R K), Variance mask sign (f i)) : Variance mask sign (bundle R f) := by
  induction R with
  | nil => exact .fixed _
  | cons K R ih => exact .conj (v .here) (ih (fun i => f (.there i)) (fun i => v (.there i)))

/-- The family's locally bound invariant slots are inactive when measuring
    variance in captured outer parameters. Their own positivity is separate. -/
theorem leastAtVariance {mask : Mask P} {sign} (b : Bodies S N R P G)
    (v : forall {K} (i : Slot R K), Variance (blockMask R mask) sign (b i))
    (i : Slot R K) (args : Substitution S K G) : Variance mask sign (leastAt b i args) := by
  apply allPredicatesVariance
  apply Variance.lolli
  . apply Variance.bang
    apply bundleVariance
    intro J j
    apply Variance.allArguments
    apply Variance.lolli
    . simpa only [Bool.not_not] using v j
    . exact .inactive _ _ (blockMaskLeft R mask j)
  . exact .inactive _ _ (blockMaskLeft R mask i)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
