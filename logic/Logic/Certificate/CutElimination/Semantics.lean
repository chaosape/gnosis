import Logic.Certificate.CutElimination.References
import Logic.Certificate.CutElimination.Apply
import Logic.Certificate.Semantics

namespace Logic.Certificate.CutElimination

theorem tryEliminateCutsValid {t claim u} (h : tryEliminateCuts t claim = some u) :
    Logic.Valid claim.1 claim.2 := valid (tryEliminateCutsCorrect h).1

theorem eliminateReferenceCutsValid {es claim u} (h : eliminateReferenceCuts es claim = some u) :
    Logic.Valid claim.1 claim.2 := valid (eliminateReferenceCutsCorrect h).1

theorem applyAndEliminateCutsValid {p q G D A C result}
    (h : applyAndEliminateCuts p q G D A C = some result) : Logic.Valid (G ++ D) C :=
  valid (applyAndEliminateCutsCorrect h).1

end Logic.Certificate.CutElimination
