import Logic.FirstOrder.Certificate.Check
import Logic.FirstOrder.Indexed.Soundness

namespace Logic.FirstOrder.Certificate

theorem valid {t claim} (h : accepts t claim = true) :
    FirstOrder.Valid claim.assumptions claim.conclusion := FirstOrder.soundness (sound h)

theorem algebraValid {t claim} (h : accepts t claim = true) :
    FirstOrder.Indexed.Valid claim.assumptions claim.conclusion :=
  FirstOrder.Indexed.soundness (sound h)

end Logic.FirstOrder.Certificate
