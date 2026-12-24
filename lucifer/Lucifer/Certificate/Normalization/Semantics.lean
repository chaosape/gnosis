import Lucifer.Certificate.Normalization.References
import Lucifer.Certificate.Normalization.Apply
import Lucifer.Certificate.Semantics

namespace Lucifer.Certificate.Normalization

theorem normalizeValid {t claim u} (h : normalize t claim = some u) :
    Lucifer.Valid claim.1 claim.2 := valid (normalizeCorrect h).1

theorem normalizeReferencesValid {es claim u} (h : normalizeReferences es claim = some u) :
    Lucifer.Valid claim.1 claim.2 := valid (normalizeReferencesCorrect h).1

theorem applyNormalizedValid {p q G D A C result}
    (h : applyNormalized p q G D A C = some result) : Lucifer.Valid (G ++ D) C :=
  valid (applyNormalizedCorrect h).1

end Lucifer.Certificate.Normalization
