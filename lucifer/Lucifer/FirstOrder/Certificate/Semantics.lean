import Lucifer.FirstOrder.Certificate.Check
import Lucifer.FirstOrder.Indexed.Soundness

namespace Lucifer.FirstOrder.Certificate

theorem valid {t claim} (h : accepts t claim = true) :
    FirstOrder.Valid claim.assumptions claim.conclusion := FirstOrder.soundness (sound h)

theorem algebraValid {t claim} (h : accepts t claim = true) :
    FirstOrder.Indexed.Valid claim.assumptions claim.conclusion :=
  FirstOrder.Indexed.soundness (sound h)

end Lucifer.FirstOrder.Certificate
