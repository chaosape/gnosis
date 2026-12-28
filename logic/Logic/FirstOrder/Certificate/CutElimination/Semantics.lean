import Logic.FirstOrder.Certificate.CutElimination.References
import Logic.FirstOrder.Certificate.CutElimination.Instantiate
import Logic.FirstOrder.Certificate.Semantics

namespace Logic.FirstOrder.Certificate.CutElimination

theorem tryEliminateCutsValid {t claim u} (h : tryEliminateCuts t claim = some u) :
    FirstOrder.Valid claim.assumptions claim.conclusion := valid (tryEliminateCutsCorrect h).1

theorem eliminateReferenceCutsValid {es claim u} (h : eliminateReferenceCuts es claim = some u) :
    FirstOrder.Valid claim.assumptions claim.conclusion := valid (eliminateReferenceCutsCorrect h).1

theorem applyAndEliminateCutsValid {H} {G D : Context H} {A C p q result}
    (h : applyAndEliminateCuts p q G D A C = some result) : FirstOrder.Valid (G ++ D) C :=
  valid (applyAndEliminateCutsCorrect h).1

theorem tryEliminateCutsAlgebraValid {t claim u} (h : tryEliminateCuts t claim = some u) :
    FirstOrder.Indexed.Valid claim.assumptions claim.conclusion := algebraValid (tryEliminateCutsCorrect h).1

theorem eliminateReferenceCutsAlgebraValid {es claim u} (h : eliminateReferenceCuts es claim = some u) :
    FirstOrder.Indexed.Valid claim.assumptions claim.conclusion := algebraValid (eliminateReferenceCutsCorrect h).1

theorem instantiateAndEliminateCutsValid {G H} {sigma : Substitution G H}
    {D : Context G} {A t result} (h : instantiateAndEliminateCuts sigma D A t = some result) :
    FirstOrder.Valid (substituteContext sigma D) (substituteFormula sigma A) :=
  valid (instantiateAndEliminateCutsCorrect h).1

theorem applyInstantiatedValid {G H} {sigma : Substitution G H} {V : Context G}
    {A : Formula G} {D : Context H} {C p q result}
    (h : applyInstantiated sigma V A D C p q = some result) :
    FirstOrder.Valid (substituteContext sigma V ++ D) C := valid (applyInstantiatedCorrect h).1

theorem instantiateAndEliminateCutsAlgebraValid {G H} {sigma : Substitution G H}
    {D : Context G} {A t result} (h : instantiateAndEliminateCuts sigma D A t = some result) :
    FirstOrder.Indexed.Valid (substituteContext sigma D) (substituteFormula sigma A) :=
  algebraValid (instantiateAndEliminateCutsCorrect h).1

theorem applyInstantiatedAlgebraValid {G H} {sigma : Substitution G H} {V : Context G}
    {A : Formula G} {D : Context H} {C p q result}
    (h : applyInstantiated sigma V A D C p q = some result) :
    FirstOrder.Indexed.Valid (substituteContext sigma V ++ D) C := algebraValid (applyInstantiatedCorrect h).1

end Logic.FirstOrder.Certificate.CutElimination
