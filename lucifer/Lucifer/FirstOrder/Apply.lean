import Lucifer.FirstOrder.Cut

namespace Lucifer.FirstOrder

/-- Apply a previously proved implication at a typed substitution. The caller
    supplies its antecedent. Each resource used to prove the implication
    remains in the resulting context at its instantiated type. -/
theorem applyTheorem {H K : List Ty} {G : Context H} {D : Context K} {A B : Formula H}
    (rule : Provable G (.lolli A B)) (sigma : Substitution H K)
    (argument : CutFree D (substituteFormula sigma A)) :
    CutFree (substituteContext sigma G ++ D) (substituteFormula sigma B) := by
  have instantiated := cutElimination (substituteDerivation rule sigma)
  apply cutAdmissible instantiated
  rw [substituteFormula]
  simpa only [List.append_nil] using
    (Derives.lolliL (Delta := []) argument (Derives.id (A := substituteFormula sigma B)))

end Lucifer.FirstOrder
