import Lucifer.Nominal.Certificate.Reference.Complete
import Lucifer.Nominal.Certificate.Semantics

namespace Lucifer.Nominal.Prefix.Certificate.Reference

theorem goalValid {k G} {g : History k G} {es D B}
    (h : checkReferences es (.goal g (D,B)) = true) : Prefix.Valid g D B :=
  Prefix.soundness (referencesSound h)

theorem useValid {k G} {g : History k G} {es A D B}
    (h : checkReferences es (.use g (A,D,B)) = true) : Entails.Valid g A D B :=
  Entails.soundness (referencesSound h)

theorem firstOrderValid {es s} (h : checkReferences es (.fo s) = true) :
    FirstOrder.Valid s.assumptions s.conclusion := FirstOrder.soundness (referencesSound h)

end Lucifer.Nominal.Prefix.Certificate.Reference
