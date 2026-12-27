import Logic.HigherOrder.BetaEta.Normalization
import Logic.HigherOrder.Equality

namespace Logic.HigherOrder

/-- A complete executable beta/eta equivalence checker, with no fuel bound. -/
def checkBetaEta {S G A} (t u : Term S G A) : Bool :=
  decide (BetaEta.normalize t = BetaEta.normalize u)

theorem checkBetaEta_iff {S G A} (t u : Term S G A) :
    checkBetaEta t u = true <-> Convert t u := by
  simp only [checkBetaEta, decide_eq_true_eq]
  exact (BetaEta.convert_iff_normalize_eq t u).symm

theorem checkBetaEtaSound {S G A} {t u : Term S G A} (h : checkBetaEta t u = true) : Convert t u :=
  (checkBetaEta_iff t u).mp h

theorem checkBetaEtaRejects {S G A} (t u : Term S G A) :
    checkBetaEta t u = false <-> Not (Convert t u) := by
  rw [<- checkBetaEta_iff]
  cases checkBetaEta t u <;> simp

instance {S G A} (t u : Term S G A) : Decidable (Convert t u) :=
  decidable_of_iff (checkBetaEta t u = true) (checkBetaEta_iff t u)

end Logic.HigherOrder
