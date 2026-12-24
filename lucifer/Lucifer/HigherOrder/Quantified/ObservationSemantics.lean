import Lucifer.HigherOrder.Quantified.FormulaSubstitution
import Lucifer.HigherOrder.Quantified.Semantics

namespace Lucifer.HigherOrder.Quantified

variable {S : Signature} {p : Ty S.arity}

namespace ObservationSubstitution

def parameterEnvironment (M : ResourceInterpretation S p) (x : M.terms.types.interp p) :
    Environment M.terms [p]
  | _, .here => x
  | _, .there v => nomatch v

/-- Reinterpret observation through a resource formula, leaving term domains
    and resource composition fixed. Stability is proved, not postulated. -/
def resourceTemplate (M : ResourceInterpretation S p) (B : Formula S p [p]) :
    ResourceInterpretation S p where
  terms := M.terms
  resources := M.resources
  observe x := .mk (interp M B (parameterEnvironment M x)) (interpStable M B _)

theorem interpTemplate (M : ResourceInterpretation S p) (B : Formula S p [p])
    {G} (A : Formula S p G) (env : Environment M.terms G) :
    interp M ((template B).onFormula A) env = interp (resourceTemplate M B) A env := by
  induction A with
  | atom a =>
    induction a using Quotient.inductionOn with
    | _ t =>
      change interp M (substituteFormula (parameter t) B) env =
        interp M B (parameterEnvironment M (eval M.terms t env))
      rw [interpSubstitution]
      congr 1
      funext C v
      cases v with
      | here => rfl
      | there v => cases v
  | one | top | zero => rfl
  | tensor A C ih jh | lolli A C ih jh | conj A C ih jh | plus A C ih jh =>
    simp only [onFormula, interp, ih, jh]; rfl
  | bang A ih => simp only [onFormula, interp, ih]; rfl
  | all s A ih | ex s A ih => simp only [onFormula, interp, ih]; rfl

theorem contextTemplate (M : ResourceInterpretation S p) (B : Formula S p [p])
    {G} (V : Context S p G) (env : Environment M.terms G) :
    interpContext M ((template B).onContext V) env =
      interpContext (resourceTemplate M B) V env := by
  induction V with
  | nil => rfl
  | cons A V ih =>
    change M.resources.pcm.star (interp M ((template B).onFormula A) env)
      (interpContext M ((template B).onContext V) env) = _
    rw [interpTemplate, ih]
    rfl

theorem validTemplate (B : Formula S p [p]) {G} {V : Context S p G} {A : Formula S p G}
    (h : Valid V A) : Valid ((template B).onContext V) ((template B).onFormula A) := by
  intro M env r input
  rw [contextTemplate] at input
  rw [interpTemplate]
  exact h (resourceTemplate M B) env r input

/-- Every natural observation substitution has a concrete resource revaluation,
    since naturality forces its images to come from a single template. -/
theorem interpReplacement (M : ResourceInterpretation S p) (theta : ObservationSubstitution S p)
    {G} (A : Formula S p G) (env : Environment M.terms G) :
    interp M (theta.onFormula A) env =
      interp (resourceTemplate M (theta.onFormula (atom (Term.var (G := [p]) .here)))) A env := by
  rw [<- theta.templateRepresentation A]
  exact interpTemplate M _ A env

theorem validReplacement (theta : ObservationSubstitution S p) {G}
    {V : Context S p G} {A : Formula S p G} (h : Valid V A) :
    Valid (theta.onContext V) (theta.onFormula A) := by
  have transformed := validTemplate (theta.onFormula (atom (Term.var (G := [p]) .here))) h
  rw [theta.contextTemplateRepresentation, theta.templateRepresentation] at transformed
  exact transformed

end ObservationSubstitution
end Lucifer.HigherOrder.Quantified
