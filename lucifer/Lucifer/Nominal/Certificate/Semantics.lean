import Lucifer.Nominal.Certificate.Entailment
import Lucifer.Nominal.EntailmentSemantics

namespace Lucifer.Nominal.Prefix.Certificate
open FirstOrder

theorem valid {k G} {g : History k G} {t : Tree g} {claim} (h : accepts t claim = true) :
    Prefix.Valid g claim.1 claim.2 := Prefix.soundness (sound h)

theorem UseTree.valid {k G} {g : History k G} {t : UseTree g} {claim}
    (h : t.accepts claim = true) : Entails.Valid g claim.1 claim.2.1 claim.2.2 :=
  Entails.soundness (t.acceptedSound h)

end Lucifer.Nominal.Prefix.Certificate
