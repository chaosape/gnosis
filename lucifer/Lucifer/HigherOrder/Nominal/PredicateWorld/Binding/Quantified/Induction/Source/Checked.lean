import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Family
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Check

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
open Inductive.Kernel.Predicate (Slot Template Definition)
open Inductive.Mutual.Nested
variable {S : Signature} {N : List (Ty S.arity)} {R P G}

mutual
  /-- Source polarity checking agrees literally with checking its quantified
      expansion, including nested local encodings. -/
  theorem templateChecked {P G} (a : Template S N P G) (sign : Bool) :
      checkVariance (fun _ => true) sign (template a) = a.checkVariance (fun _ => true) sign := by
    match a with
    | .hole i args => cases sign <;> rfl
    | .fixed a => exact (Family.Deep.embedVariance _ _ _).checked
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [template, checkVariance, Template.checkVariance, templateChecked]
    | .bang a | .all s a | .ex s a | .nabla s allowed a =>
      simp only [template, checkVariance, Template.checkVariance, templateChecked]
    | .mu b args =>
      rw [template, checkLeastAt, checkVarianceSubstitute, definitionChecked]
      rfl
  termination_by structural a

  theorem definitionChecked {P K G} (b : Definition S N P K G) (sign : Bool) :
      checkVariance (extendMask K (fun _ => true)) sign (definition b) = b.checkVariance (fun _ => true) sign := by
    match b with
    | .recur args => rfl
    | .fixed a =>
      rw [definition, checkVarianceRename (template a) (fun i => .there i) (fun _ => true) _ sign (fun _ => rfl), templateChecked]
      rfl
    | .tensor a b | .conj a b | .plus a b =>
      simp only [definition, checkVariance, Definition.checkVariance, definitionChecked]
    | .lolli a b =>
      simp only [definition, checkVariance, Definition.checkVariance]
      rw [checkVarianceRename (template a) (fun i => .there i) (fun _ => true) _ (!sign) (fun _ => rfl),
        templateChecked, definitionChecked]
    | .bang a | .all s a | .ex s a | .nabla s allowed a =>
      simp only [definition, checkVariance, Definition.checkVariance, definitionChecked]
  termination_by structural b
end

theorem familyCheckAgreement (e : Equations S N R) : Family.check (bodies (P := P) (G := G) e) = check e := by
  unfold Family.check check
  have eq : @Eq ({K : List (Ty S.arity)} -> Slot R K -> Bool)
      (fun i => checkVariance (Family.familyMask R P) true (bodies (G := G) e i))
      (fun i => (e i).checkVariance (fun _ => true) true) := by
    funext K i
    rw [bodies, Family.Deep.raise, checkVarianceSubstitute,
      checkVarianceRename (template (e i)) (Slots.left P) (fun _ => true) (Family.familyMask R P) true
        (fun j => Slots.joinLeft (fun _ => true) (fun _ => false) j), templateChecked]
  rw [eq]

/-- Both routes return the same formulas, and reject exactly the same source
    trees. There is no second, stronger positivity restriction after elaboration. -/
theorem familyCompileAgreement (e : Equations S N R) :
    Family.compile (bodies (P := P) (G := G) e) = compile e := by
  unfold Family.compile compile
  rw [familyCheckAgreement]
  rfl

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
