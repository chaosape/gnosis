import Lucifer.Nominal.Equational.Metatheory
import Lucifer.FirstOrder.Indexed.Separation

namespace Lucifer.Nominal.Equational
open FirstOrder
variable {N : List Ty}

theorem resourceDistribution {G} (w : World N G) (A B C : Scoped.Formula N G) :
    Valid w [.conj A (.plus B C)] (.plus (.conj A B) (.conj A C)) := by
  intro M env legal r input
  rw [Scoped.interpContextSingleton] at input
  exact input.2.elim (fun b => .inl (.intro input.1 b)) (fun c => .inr (.intro input.1 c))

/-- Equality and freshness elimination do not repair the additive gap in
    pointwise resource semantics. Completeness requires a wider model class. -/
theorem cofiniteResourceIncomplete :
    Not (forall {G} (hist : Scoped.History N G) (Gamma : Scoped.Context N G) (C : Scoped.Formula N G),
      Valid (World.base hist) Gamma C -> Provable (World.base hist) Gamma C) := by
  intro complete
  apply FirstOrder.Indexed.diamondCountermodel
  apply FirstOrder.Indexed.soundness
  apply (Synchronized.conservative (N := N) [FirstOrder.Indexed.distributionInput]
    FirstOrder.Indexed.distributionOutput).mp
  apply (conservative .empty [Linear.embed FirstOrder.Indexed.distributionInput]
    (Linear.embed FirstOrder.Indexed.distributionOutput)).mp
  apply complete
  change Valid (World.base .empty) [.conj _ (.plus _ _)] (.plus (.conj _ _) (.conj _ _))
  exact resourceDistribution _ _ _ _

end Lucifer.Nominal.Equational
