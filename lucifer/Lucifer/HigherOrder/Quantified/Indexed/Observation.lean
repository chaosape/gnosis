import Lucifer.HigherOrder.Quantified.Indexed.Model
import Lucifer.HigherOrder.Quantified.FormulaSubstitution

namespace Lucifer.HigherOrder.Quantified.Indexed

variable {S : Signature} {p : Ty S.arity}

namespace Doctrine

/-- Every natural replacement revalues the atomic observations of a doctrine.
    The algebra and quantifier adjoints are unchanged. -/
def replaceObservations (M : Doctrine S p) (theta : ObservationSubstitution S p) : Doctrine S p :=
  { M with
    atom a := M.interp (theta.image a)
    atomMap sigma a := by rw [theta.natural, M.interpSubst] }

theorem interpReplacement (M : Doctrine S p) (theta : ObservationSubstitution S p)
    {G} (A : Formula S p G) :
    M.interp (theta.onFormula A) = (M.replaceObservations theta).interp A := by
  induction A with
  | atom | one | top | zero => rfl
  | tensor A B ih jh | lolli A B ih jh | conj A B ih jh | plus A B ih jh =>
    simp only [ObservationSubstitution.onFormula, interp, ih, jh]; rfl
  | bang A ih | all s A ih | ex s A ih =>
    simp only [ObservationSubstitution.onFormula, interp, ih]; rfl

theorem contextReplacement (M : Doctrine S p) (theta : ObservationSubstitution S p)
    {G} (V : Context S p G) :
    M.context (theta.onContext V) = (M.replaceObservations theta).context V := by
  induction V with
  | nil => rfl
  | cons A V ih =>
    change (M.fiber G).mul (M.interp (theta.onFormula A)) (M.context (theta.onContext V)) = _
    rw [M.interpReplacement, ih]
    rfl

theorem validReplacementIff (M : Doctrine S p) (theta : ObservationSubstitution S p)
    {G} (V : Context S p G) (A : Formula S p G) :
    M.Valid (theta.onContext V) (theta.onFormula A) <-> (M.replaceObservations theta).Valid V A := by
  unfold Valid
  rw [M.contextReplacement, M.interpReplacement]
  rfl

end Doctrine

theorem validReplacement (theta : ObservationSubstitution S p) {G}
    {V : Context S p G} {A : Formula S p G} (h : Valid V A) :
    Valid (theta.onContext V) (theta.onFormula A) :=
  fun M => (M.validReplacementIff theta V A).mpr (h (M.replaceObservations theta))

end Lucifer.HigherOrder.Quantified.Indexed
