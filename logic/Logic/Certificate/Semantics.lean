import Logic.Certificate.Check
import Logic.Metatheory.Soundness

namespace Logic.Certificate

theorem valid {t claim} (h : accepts t claim = true) : Logic.Valid claim.1 claim.2 :=
  resourceSoundness (sound h)

end Logic.Certificate
