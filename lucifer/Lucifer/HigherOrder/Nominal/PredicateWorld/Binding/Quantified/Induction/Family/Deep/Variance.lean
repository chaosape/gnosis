import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Naturality

import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Variance

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
open Inductive.Kernel.Predicate (Slot)
open Inductive.Mutual.Nested
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P : List (List (Ty S.arity))} {G : List (Ty S.arity)}

/-- A formula with no active slots has either variance. Bound slots remain inactive. -/
theorem unmarkedVariance {P G} (a : Formula S N P G) (mask : Mask P)
    (inactive : forall {K} (i : Slot P K), mask i = false) (sign : Bool) : Variance mask sign a := by
  induction a generalizing sign with
  | fixed a => exact .fixed a
  | pred i args => exact .inactive i args (inactive i)
  | tensor a b ia ib => exact .tensor (ia mask inactive sign) (ib mask inactive sign)
  | lolli a b ia ib => exact .lolli (ia mask inactive (!sign)) (ib mask inactive sign)
  | conj a b ia ib => exact .conj (ia mask inactive sign) (ib mask inactive sign)
  | plus a b ia ib => exact .plus (ia mask inactive sign) (ib mask inactive sign)
  | bang a ia => exact .bang (ia mask inactive sign)
  | all s a ia => exact .all (ia mask inactive sign)
  | ex s a ia => exact .ex (ia mask inactive sign)
  | nabla s allowed a ia => exact .nabla allowed (ia mask inactive sign)
  | allPred K a ia =>
    apply Variance.allPred
    apply ia _ _ sign
    intro J i
    cases i with
    | here => rfl
    | there i => exact inactive i
  | exPred K a ia =>
    apply Variance.exPred
    apply ia _ _ sign
    intro J i
    cases i with
    | here => rfl
    | there i => exact inactive i

theorem embedVariance (a : Inductive.Positive.Formula S N G) (mask : Mask P) (sign : Bool) :
    Variance mask sign (embed a) := by
  let emptyMask : Mask ([] : List (List (Ty S.arity))) := fun {K} (i : Slot [] K) => nomatch i
  let fromEmpty : Renaming [] P := fun {K} (i : Slot [] K) => nomatch i
  have v := unmarkedVariance (embed (P := []) a) emptyMask (fun i => nomatch i) sign
  have result := v.rename fromEmpty mask (fun i => nomatch i)
  rw [embedRename] at result
  exact result

theorem patternVariance {R P G sign} (a : Inductive.Positive.Pattern S N R sign G) :
    Variance (familyMask R P) sign (pattern a) := by
  match a with
  | .recur i args => exact .active _ _ (Slots.joinLeft _ _ i)
  | .fixed a => exact embedVariance a _ _
  | .tensor a b => exact .tensor (patternVariance a) (patternVariance b)
  | .lolli a b => exact .lolli (patternVariance a) (patternVariance b)
  | .conj a b => exact .conj (patternVariance a) (patternVariance b)
  | .plus a b => exact .plus (patternVariance a) (patternVariance b)
  | .bang a => exact .bang (patternVariance a)
  | .all s a => exact .all (patternVariance a)
  | .ex s a => exact .ex (patternVariance a)
  | .nabla s allowed a => exact .nabla allowed (patternVariance a)
termination_by structural a

theorem bodiesPositive (b : Inductive.Positive.Family S N R) : Positive (bodies (P := P) (G := G) b) :=
  fun i => (patternVariance (b i)).substitute (formalArguments _ G)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
