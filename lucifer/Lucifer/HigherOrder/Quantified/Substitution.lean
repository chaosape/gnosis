import Lucifer.HigherOrder.Quantified.Syntax

namespace Lucifer.HigherOrder.Quantified

variable {S : Signature} {p : Ty S.arity} {G H K : List (Ty S.arity)}

abbrev identitySubstitution (G : List (Ty S.arity)) : Substitution S G G := Term.var
abbrev composeSubstitution (sigma : Substitution S G H) (tau : Substitution S H K) :
    Substitution S G K := fun v => subst tau (sigma v)
abbrev liftSubstitution (s : Ty S.arity) (sigma : Substitution S G H) : Substitution S (s :: G) (s :: H) := sigma.lift s
abbrev weakeningSubstitution (s : Ty S.arity) : Substitution S G (s :: G) := fun v => .var (.there v)
abbrev instantiateSubstitution (s : Ty S.arity) (t : Term S G s) : Substitution S (s :: G) G := Substitution.single t
abbrev substitute {s : Ty S.arity} (sigma : Substitution S G H) (t : Term S G s) := subst sigma t

def substituteFormula {G H : List (Ty S.arity)} (sigma : Substitution S G H) : Formula S p G -> Formula S p H
  | .atom a => .atom (Linear.substituteAtom sigma a)
  | .one => .one
  | .tensor A B => .tensor (substituteFormula sigma A) (substituteFormula sigma B)
  | .lolli A B => .lolli (substituteFormula sigma A) (substituteFormula sigma B)
  | .conj A B => .conj (substituteFormula sigma A) (substituteFormula sigma B)
  | .plus A B => .plus (substituteFormula sigma A) (substituteFormula sigma B)
  | .top => .top
  | .zero => .zero
  | .bang A => .bang (substituteFormula sigma A)
  | .all s A => .all s (substituteFormula (liftSubstitution s sigma) A)
  | .ex s A => .ex s (substituteFormula (liftSubstitution s sigma) A)

def weakenFormula (s : Ty S.arity) (A : Formula S p G) := substituteFormula (weakeningSubstitution s) A
def weakenContext (s : Ty S.arity) (Gamma : Context S p G) := Gamma.map (weakenFormula s)
def instantiate (s : Ty S.arity) (t : Term S G s) (A : Formula S p (s :: G)) :=
  substituteFormula (instantiateSubstitution s t) A

private theorem liftIdentity (s : Ty S.arity) :
    (liftSubstitution s (identitySubstitution G) : Substitution S (s :: G) (s :: G)) =
      (identitySubstitution (s :: G) : Substitution S (s :: G) (s :: G)) := by
  funext A v
  cases v <;> rfl

private theorem liftComposition (s : Ty S.arity) (sigma : Substitution S G H)
    (tau : Substitution S H K) :
    (composeSubstitution (liftSubstitution s sigma) (liftSubstitution s tau) :
      Substitution S (s :: G) (s :: K)) =
      (liftSubstitution s (composeSubstitution sigma tau) : Substitution S (s :: G) (s :: K)) := by
  funext A v
  cases v with
  | here => rfl
  | there v => exact substWeaken (sigma v) tau

theorem substituteFormulaIdentity (A : Formula S p G) :
    substituteFormula (identitySubstitution G) A = A := by
  induction A with
  | atom a => exact congrArg Formula.atom (Linear.substituteAtomIdentity a)
  | one | top | zero => rfl
  | tensor A B ih jh | lolli A B ih jh | conj A B ih jh | plus A B ih jh =>
    simp only [substituteFormula, ih, jh]
  | bang A ih => simp only [substituteFormula, ih]
  | all s A ih | ex s A ih => simp only [substituteFormula, liftIdentity, ih]

theorem substituteFormulaComposition (sigma : Substitution S G H) (tau : Substitution S H K)
    (A : Formula S p G) : substituteFormula tau (substituteFormula sigma A) =
      substituteFormula (composeSubstitution sigma tau) A := by
  induction A generalizing H K with
  | atom a => exact congrArg Formula.atom (Linear.substituteAtomComposition sigma tau a)
  | one | top | zero => rfl
  | tensor A B ih jh | lolli A B ih jh | conj A B ih jh | plus A B ih jh =>
    simp only [substituteFormula, ih, jh]
  | bang A ih => simp only [substituteFormula, ih]
  | all s A ih | ex s A ih => simp only [substituteFormula, ih, liftComposition]

theorem substituteByWeakening {s : Ty S.arity} (a : Ty S.arity) (t : Term S G s) :
    subst (weakeningSubstitution a) t = weaken a t := by
  simpa only [substIdentity, rename, weaken, weakeningSubstitution] using (renameSubst t Term.var (fun v => Var.there (B := a) v)).symm

@[simp] theorem substituteWeakeningCommutes (sigma : Substitution S G H)
    (s : Ty S.arity) (A : Formula S p G) :
    substituteFormula (liftSubstitution s sigma) (weakenFormula s A) =
      weakenFormula s (substituteFormula sigma A) := by
  unfold weakenFormula
  rw [substituteFormulaComposition, substituteFormulaComposition]
  congr 1
  funext B v
  exact (substituteByWeakening s (sigma v)).symm

theorem instantiateWeakenFormula (s : Ty S.arity) (t : Term S G s) (A : Formula S p G) :
    substituteFormula (instantiateSubstitution s t) (weakenFormula s A) = A := by
  unfold weakenFormula
  rw [substituteFormulaComposition]
  exact substituteFormulaIdentity A

theorem substituteInstantiate (sigma : Substitution S G H) (s : Ty S.arity)
    (t : Term S G s) (A : Formula S p (s :: G)) :
    substituteFormula sigma (instantiate s t A) =
      instantiate s (substitute sigma t) (substituteFormula (liftSubstitution s sigma) A) := by
  unfold instantiate
  rw [substituteFormulaComposition, substituteFormulaComposition]
  congr 1
  funext B v
  cases v with
  | here => rfl
  | there v => exact (HigherOrder.instantiateWeaken (sigma v) (subst sigma t)).symm

theorem substituteFormulaSize {source : List (Ty S.arity)} {A : Formula S p source} :
    forall {target : List (Ty S.arity)} (sigma : Substitution S source target),
      formulaSize (substituteFormula sigma A) = formulaSize A := by
  induction A with
  | atom => intro target sigma; rfl
  | tensor _ _ ihA ihB => intro target sigma; simp [formulaSize, substituteFormula, ihA sigma, ihB sigma]
  | lolli _ _ ihA ihB => intro target sigma; simp [formulaSize, substituteFormula, ihA sigma, ihB sigma]
  | conj _ _ ihA ihB => intro target sigma; simp [formulaSize, substituteFormula, ihA sigma, ihB sigma]
  | plus _ _ ihA ihB => intro target sigma; simp [formulaSize, substituteFormula, ihA sigma, ihB sigma]
  | one | top | zero => intro target sigma; rfl
  | bang A ih => intro target sigma; simp only [formulaSize, substituteFormula, ih sigma]
  | all sort body ih => intro target sigma; simp [formulaSize, substituteFormula, ih (liftSubstitution sort sigma)]
  | ex sort body ih => intro target sigma; simp [formulaSize, substituteFormula, ih (liftSubstitution sort sigma)]

theorem instantiateFormulaSize {context : List (Ty S.arity)} (sort : Ty S.arity)
    (term : Term S context sort) (body : Formula S p (sort :: context)) :
    formulaSize (instantiate sort term body) = formulaSize body := by
  unfold instantiate
  exact substituteFormulaSize (instantiateSubstitution sort term)

theorem instantiateSmallerThanQuantifier {context : List (Ty S.arity)} (sort : Ty S.arity)
    (term : Term S context sort) (body : Formula S p (sort :: context)) :
    formulaSize (instantiate sort term body) < formulaSize (Formula.all sort body) := by
  rw [instantiateFormulaSize]
  simp [formulaSize]

theorem instantiateSmallerThanExistential {context : List (Ty S.arity)} (sort : Ty S.arity)
    (term : Term S context sort) (body : Formula S p (sort :: context)) :
    formulaSize (instantiate sort term body) < formulaSize (Formula.ex sort body) := by
  rw [instantiateFormulaSize]
  simp [formulaSize]

theorem tensorLeftSmaller {context : List (Ty S.arity)} (A B : Formula S p context) :
    formulaSize A < formulaSize (Formula.tensor A B) := by
  simp [formulaSize]
  omega

theorem tensorRightSmaller {context : List (Ty S.arity)} (A B : Formula S p context) :
    formulaSize B < formulaSize (Formula.tensor A B) := by
  simp [formulaSize]
  omega

theorem lolliLeftSmaller {context : List (Ty S.arity)} (A B : Formula S p context) :
    formulaSize A < formulaSize (Formula.lolli A B) := by
  simp [formulaSize]
  omega

theorem lolliRightSmaller {context : List (Ty S.arity)} (A B : Formula S p context) :
    formulaSize B < formulaSize (Formula.lolli A B) := by
  simp [formulaSize]
  omega

theorem conjLeftSmaller {context : List (Ty S.arity)} (A B : Formula S p context) :
    formulaSize A < formulaSize (Formula.conj A B) := by
  simp [formulaSize]
  omega

theorem conjRightSmaller {context : List (Ty S.arity)} (A B : Formula S p context) :
    formulaSize B < formulaSize (Formula.conj A B) := by
  simp [formulaSize]
  omega

theorem plusLeftSmaller {context : List (Ty S.arity)} (A B : Formula S p context) :
    formulaSize A < formulaSize (Formula.plus A B) := by
  simp [formulaSize]
  omega

theorem plusRightSmaller {context : List (Ty S.arity)} (A B : Formula S p context) :
    formulaSize B < formulaSize (Formula.plus A B) := by
  simp [formulaSize]
  omega

/-- Pointwise conversion of substitutions remains valid under quantifiers. -/
theorem substituteFormulaCongruence (A : Formula S p G) (sigma tau : Substitution S G H)
    (h : forall {B} (v : Var G B), Convert (sigma v) (tau v)) :
    substituteFormula sigma A = substituteFormula tau A := by
  induction A generalizing H with
  | atom a =>
    apply congrArg Formula.atom
    induction a using Quotient.inductionOn with
    | _ t => exact Quotient.sound (substCongruence t sigma tau h)
  | one | top | zero => rfl
  | tensor A B ih jh | lolli A B ih jh | conj A B ih jh | plus A B ih jh =>
    simp only [substituteFormula, ih sigma tau h, jh sigma tau h]
  | bang A ih => exact congrArg Formula.bang (ih sigma tau h)
  | all s A ih | ex s A ih =>
    simp only [substituteFormula]
    congr 1
    apply ih
    intro B v
    cases v with
    | here => exact .refl _
    | there v => exact (h v).renaming (fun v => .there v)

end Lucifer.HigherOrder.Quantified
