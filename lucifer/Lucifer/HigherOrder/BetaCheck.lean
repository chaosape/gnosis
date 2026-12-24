import Lucifer.HigherOrder.Equality
import Lucifer.HigherOrder.Normalization

namespace Lucifer.HigherOrder

/-- A complete decision procedure for beta equivalence, with no fuel input. -/
def checkBeta {S G A} (t u : Term S G A) : Bool := decide (normalize t = normalize u)

theorem checkBeta_iff {S G A} (t u : Term S G A) :
    checkBeta t u = true <-> BetaEquivalent t u := by
  simp only [checkBeta, decide_eq_true_eq]
  exact (betaEquivalent_iff_normalize_eq t u).symm

theorem checkBetaSound {S G A} {t u : Term S G A} (h : checkBeta t u = true) : Convert t u :=
  ((checkBeta_iff t u).mp h).convert

theorem checkBetaRejects {S G A} (t u : Term S G A) :
    checkBeta t u = false <-> Not (BetaEquivalent t u) := by
  rw [<- checkBeta_iff]
  cases checkBeta t u <;> simp

instance {S G A} (t u : Term S G A) : Decidable (BetaEquivalent t u) :=
  decidable_of_iff (checkBeta t u = true) (checkBeta_iff t u)

end Lucifer.HigherOrder
