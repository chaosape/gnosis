import Lucifer.Nominal.Certificate.Plan
import Lucifer.Nominal.Certificate.Semantics

namespace Lucifer.Nominal.Prefix.Certificate
open FirstOrder

theorem Plan.valid {k G} {g : History k G} {p : Plan g} {claim}
    (h : p.accepts claim = true) : Prefix.Valid g claim.1 claim.2 :=
  Prefix.soundness (p.acceptedSound h)

end Lucifer.Nominal.Prefix.Certificate
