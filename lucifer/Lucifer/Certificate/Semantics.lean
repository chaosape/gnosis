import Lucifer.Certificate.Check
import Lucifer.Metatheory.Soundness

namespace Lucifer.Certificate

theorem valid {t claim} (h : accepts t claim = true) : Lucifer.Valid claim.1 claim.2 :=
  resourceSoundness (sound h)

end Lucifer.Certificate
