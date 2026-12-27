import Logic.Certificate.Normalization.References
import Logic.Certificate.Normalization.Apply
import Logic.Certificate.Semantics

namespace Logic.Certificate.Normalization

theorem normalizeValid {t claim u} (h : normalize t claim = some u) :
    Logic.Valid claim.1 claim.2 := valid (normalizeCorrect h).1

theorem normalizeReferencesValid {es claim u} (h : normalizeReferences es claim = some u) :
    Logic.Valid claim.1 claim.2 := valid (normalizeReferencesCorrect h).1

theorem applyNormalizedValid {p q G D A C result}
    (h : applyNormalized p q G D A C = some result) : Logic.Valid (G ++ D) C :=
  valid (applyNormalizedCorrect h).1

end Logic.Certificate.Normalization
