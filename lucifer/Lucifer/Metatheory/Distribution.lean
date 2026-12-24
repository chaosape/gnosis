import Lucifer.Metatheory.Soundness
import Lucifer.Semantics.Diamond

/-! The older resource models validate more sequents than the calculus. -/
namespace Lucifer
open Formula

/-- Pointwise intersection distributes over pointwise union. -/
theorem resourceDistribution (A B C : Formula) :
    Valid [A & (B + C)] ((A & B) + (A & C)) := by
  intro M
  unfold ResourceModel.Valid
  rw [M.singleton]
  intro r h
  cases And.right h with
  | inl a => exact Or.inl (And.intro (And.left h) a)
  | inr b => exact Or.inr (And.intro (And.left h) b)

/-- Algebraic soundness alone rules out this instance, even with cut. -/
theorem noDistribution :
    Not (Provable [atom 0 & (atom 1 + atom 2)] ((atom 0 & atom 1) + (atom 0 & atom 2))) :=
  fun d => Diamond.refutesDistribution (algebraSoundness d Diamond.model)

theorem resourceIncomplete : Not (forall G C, Valid G C -> Provable G C) :=
  fun complete => noDistribution (complete _ _ (resourceDistribution (atom 0) (atom 1) (atom 2)))

end Lucifer
