import Lucifer.Nominal.Synchronized.Metatheory
import Lucifer.FirstOrder.Indexed.Separation

namespace Lucifer.Nominal.Synchronized
open FirstOrder
variable {N : List Ty}

theorem resourceDistribution {G : List Ty} (A B C : Linear.Formula N G) :
    Linear.Valid [.conj A (.plus B C)] (.plus (.conj A B) (.conj A C)) := by
  intro M env r h
  rw [Linear.interpContextSingleton] at h
  exact h.2.elim (fun b => .inl (.intro h.1 b)) (fun c => .inr (.intro h.1 c))

/-- Synchronization fixes the generic tensor gap, but cannot fix the known
    additive gap of pointwise resource models. A complete model class must
    still allow nondistributive additive interpretations. -/
theorem cofiniteResourceIncomplete :
    Not (forall {G : List Ty} (Gamma : Linear.Context N G) (C : Linear.Formula N G),
      Linear.Valid Gamma C -> Provable Gamma C) := by
  intro complete
  apply FirstOrder.Indexed.diamondCountermodel
  apply FirstOrder.Indexed.soundness
  apply (conservative (N := N) [FirstOrder.Indexed.distributionInput]
    FirstOrder.Indexed.distributionOutput).mp
  apply complete
  change Linear.Valid [Linear.Formula.conj _ (.plus _ _)] (.plus (.conj _ _) (.conj _ _))
  exact resourceDistribution _ _ _

end Lucifer.Nominal.Synchronized
