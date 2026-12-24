import Lucifer.FirstOrder.Certificate.Normalization.References
import Lucifer.FirstOrder.Certificate.Normalization.Instantiate
import Lucifer.FirstOrder.Certificate.Semantics

namespace Lucifer.FirstOrder.Certificate.Normalization

theorem normalizeValid {t claim u} (h : normalize t claim = some u) :
    FirstOrder.Valid claim.assumptions claim.conclusion := valid (normalizeCorrect h).1

theorem normalizeReferencesValid {es claim u} (h : normalizeReferences es claim = some u) :
    FirstOrder.Valid claim.assumptions claim.conclusion := valid (normalizeReferencesCorrect h).1

theorem applyNormalizedValid {H} {G D : Context H} {A C p q result}
    (h : applyNormalized p q G D A C = some result) : FirstOrder.Valid (G ++ D) C :=
  valid (applyNormalizedCorrect h).1

theorem normalizeAlgebraValid {t claim u} (h : normalize t claim = some u) :
    FirstOrder.Indexed.Valid claim.assumptions claim.conclusion := algebraValid (normalizeCorrect h).1

theorem normalizeReferencesAlgebraValid {es claim u} (h : normalizeReferences es claim = some u) :
    FirstOrder.Indexed.Valid claim.assumptions claim.conclusion := algebraValid (normalizeReferencesCorrect h).1

theorem instantiateNormalizedValid {G H} {sigma : Substitution G H}
    {D : Context G} {A t result} (h : instantiateNormalized sigma D A t = some result) :
    FirstOrder.Valid (substituteContext sigma D) (substituteFormula sigma A) :=
  valid (instantiateNormalizedCorrect h).1

theorem applyInstantiatedValid {G H} {sigma : Substitution G H} {V : Context G}
    {A : Formula G} {D : Context H} {C p q result}
    (h : applyInstantiated sigma V A D C p q = some result) :
    FirstOrder.Valid (substituteContext sigma V ++ D) C := valid (applyInstantiatedCorrect h).1

theorem instantiateNormalizedAlgebraValid {G H} {sigma : Substitution G H}
    {D : Context G} {A t result} (h : instantiateNormalized sigma D A t = some result) :
    FirstOrder.Indexed.Valid (substituteContext sigma D) (substituteFormula sigma A) :=
  algebraValid (instantiateNormalizedCorrect h).1

theorem applyInstantiatedAlgebraValid {G H} {sigma : Substitution G H} {V : Context G}
    {A : Formula G} {D : Context H} {C p q result}
    (h : applyInstantiated sigma V A D C p q = some result) :
    FirstOrder.Indexed.Valid (substituteContext sigma V ++ D) C := algebraValid (applyInstantiatedCorrect h).1

end Lucifer.FirstOrder.Certificate.Normalization
