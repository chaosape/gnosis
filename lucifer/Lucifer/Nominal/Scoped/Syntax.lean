import Lucifer.FirstOrder.Term

namespace Lucifer.Nominal.Scoped
open FirstOrder (Ty Term PredicateSymbol Substitution substitute liftSubstitution identitySubstitution substituteTermIdentity liftIdentity composeSubstitution substituteComposition liftComposition instantiateSubstitution substitutionInstantiateComposition weakeningSubstitution instantiateSubstitutionSucc)

inductive Formula (N : List Ty) : List Ty -> Type where
  | atom {context} (p : PredicateSymbol)
      (arguments : (i : Fin p.arity) -> Term context (p.domain i)) : Formula N context
  | equal {context s} (t u : Term context s) : Formula N context
  | fresh {context t} (s : Ty) (allowed : List.Mem s N)
      (name : Term context s) (value : Term context t) : Formula N context
  | tensor {context} (a b : Formula N context) : Formula N context
  | lolli {context} (a b : Formula N context) : Formula N context
  | conj {context} (a b : Formula N context) : Formula N context
  | plus {context} (a b : Formula N context) : Formula N context
  | one {context} : Formula N context
  | top {context} : Formula N context
  | zero {context} : Formula N context
  | bang {context} (a : Formula N context) : Formula N context
  | all {context} (sort : Ty) (body : Formula N (sort :: context)) : Formula N context
  | ex {context} (sort : Ty) (body : Formula N (sort :: context)) : Formula N context

  | nabla {context} (sort : Ty) (allowed : List.Mem sort N)
      (body : Formula N (sort :: context)) : Formula N context

variable {N : List Ty}

def formulaSize {context : List Ty} : Formula N context -> Nat
  | .atom _ _ | .equal _ _ | .fresh _ _ _ _ => 1
  | .tensor a b | .lolli a b | .conj a b | .plus a b => 1 + formulaSize a + formulaSize b
  | .one | .top | .zero => 1
  | .bang a => 1 + formulaSize a
  | .all _ body | .ex _ body | .nabla _ _ body => 1 + formulaSize body

def substituteFormula {source target : List Ty} (sigma : Substitution source target) :
    Formula N source -> Formula N target
  | .atom p args => .atom p (fun i => substitute sigma (args i))
  | .equal t u => .equal (substitute sigma t) (substitute sigma u)
  | .fresh s allowed n t => .fresh s allowed (substitute sigma n) (substitute sigma t)
  | .tensor a b => .tensor (substituteFormula sigma a) (substituteFormula sigma b)
  | .lolli a b => .lolli (substituteFormula sigma a) (substituteFormula sigma b)
  | .conj a b => .conj (substituteFormula sigma a) (substituteFormula sigma b)
  | .plus a b => .plus (substituteFormula sigma a) (substituteFormula sigma b)
  | .one => .one
  | .top => .top
  | .zero => .zero
  | .bang a => .bang (substituteFormula sigma a)
  | .all s body => .all s (substituteFormula (liftSubstitution s sigma) body)
  | .ex s body => .ex s (substituteFormula (liftSubstitution s sigma) body)
  | .nabla s allowed body => .nabla s allowed (substituteFormula (liftSubstitution s sigma) body)

theorem substituteFormulaIdentity {context : List Ty} (f : Formula N context) :
    substituteFormula (identitySubstitution context) f = f := by
  induction f with
  | atom p args =>
    simp only [substituteFormula]
    congr 1
    funext i
    exact substituteTermIdentity (args i)
  | tensor a b iha ihb | lolli a b iha ihb | conj a b iha ihb | plus a b iha ihb =>
    simp [substituteFormula, iha, ihb]
  | equal t u | fresh _ _ t u => simp only [substituteFormula, substituteTermIdentity]
  | one | top | zero => rfl
  | bang a ih => simp [substituteFormula, ih]
  | all s body ih => simpa [substituteFormula, liftIdentity] using ih
  | ex s body ih => simpa [substituteFormula, liftIdentity] using ih
  | nabla s allowed body ih => simpa [substituteFormula, liftIdentity] using ih

theorem substituteFormulaComposition {source middle target : List Ty}
    (sigma : Substitution source middle) (tau : Substitution middle target)
    (f : Formula N source) :
    substituteFormula tau (substituteFormula sigma f) =
      substituteFormula (composeSubstitution sigma tau) f := by
  induction f generalizing middle target tau with
  | atom p args =>
    simp only [substituteFormula]
    congr 1
    funext i
    exact substituteComposition sigma tau (args i)
  | tensor a b iha ihb | lolli a b iha ihb | conj a b iha ihb | plus a b iha ihb =>
    simp [substituteFormula, iha, ihb]
  | equal t u | fresh _ _ t u => simp only [substituteFormula, substituteComposition]
  | one | top | zero => rfl
  | bang a ih => simp [substituteFormula, ih]
  | all s body ih =>
    simp only [substituteFormula, liftComposition]
    congr 1
    exact ih (liftSubstitution s sigma) (liftSubstitution s tau)
  | ex s body ih =>
    simp only [substituteFormula, liftComposition]
    congr 1
    exact ih (liftSubstitution s sigma) (liftSubstitution s tau)
  | nabla s allowed body ih =>
    simp only [substituteFormula, liftComposition]
    congr 1
    exact ih (liftSubstitution s sigma) (liftSubstitution s tau)

def instantiate {context : List Ty} (sort : Ty) (term : Term context sort)
    (body : Formula N (sort :: context)) : Formula N context :=
  substituteFormula (instantiateSubstitution sort term) body

theorem substituteInstantiate {source target : List Ty} (sigma : Substitution source target)
    (sort : Ty) (term : Term source sort) (body : Formula N (sort :: source)) :
    substituteFormula sigma (instantiate sort term body) =
      instantiate sort (substitute sigma term)
        (substituteFormula (liftSubstitution sort sigma) body) := by
  unfold instantiate
  calc
    substituteFormula sigma (substituteFormula (instantiateSubstitution sort term) body) =
        substituteFormula (composeSubstitution (instantiateSubstitution sort term) sigma) body :=
      substituteFormulaComposition _ _ body
    _ = substituteFormula
        (composeSubstitution (liftSubstitution sort sigma)
          (instantiateSubstitution sort (substitute sigma term))) body := by
      rw [substitutionInstantiateComposition]
    _ = substituteFormula (instantiateSubstitution sort (substitute sigma term))
        (substituteFormula (liftSubstitution sort sigma) body) :=
      (substituteFormulaComposition _ _ body).symm

theorem substituteFormulaSize {source : List Ty} {A : Formula N source} :
    forall {target : List Ty} (sigma : Substitution source target),
      formulaSize (substituteFormula sigma A) = formulaSize A := by
  induction A with
  | atom | equal | fresh => intro target sigma; rfl
  | tensor _ _ ihA ihB => intro target sigma; simp [formulaSize, substituteFormula, ihA sigma, ihB sigma]
  | lolli _ _ ihA ihB => intro target sigma; simp [formulaSize, substituteFormula, ihA sigma, ihB sigma]
  | conj _ _ ihA ihB => intro target sigma; simp [formulaSize, substituteFormula, ihA sigma, ihB sigma]
  | plus _ _ ihA ihB => intro target sigma; simp [formulaSize, substituteFormula, ihA sigma, ihB sigma]
  | one | top | zero => intro target sigma; rfl
  | bang _ ih => intro target sigma; simp [formulaSize, substituteFormula, ih sigma]
  | all sort body ih => intro target sigma; simp [formulaSize, substituteFormula, ih (liftSubstitution sort sigma)]
  | ex sort body ih => intro target sigma; simp [formulaSize, substituteFormula, ih (liftSubstitution sort sigma)]
  | nabla sort allowed body ih => intro target sigma; simp [formulaSize, substituteFormula, ih (liftSubstitution sort sigma)]

theorem instantiateFormulaSize {context : List Ty} (sort : Ty)
    (term : Term context sort) (body : Formula N (sort :: context)) :
    formulaSize (instantiate sort term body) = formulaSize body := by
  unfold instantiate
  exact substituteFormulaSize (instantiateSubstitution sort term)

theorem instantiateSmallerThanQuantifier {context : List Ty} (sort : Ty)
    (term : Term context sort) (body : Formula N (sort :: context)) :
    formulaSize (instantiate sort term body) < formulaSize (Formula.all sort body) := by
  rw [instantiateFormulaSize]
  simp [formulaSize]

theorem instantiateSmallerThanExistential {context : List Ty} (sort : Ty)
    (term : Term context sort) (body : Formula N (sort :: context)) :
    formulaSize (instantiate sort term body) < formulaSize (Formula.ex sort body) := by
  rw [instantiateFormulaSize]
  simp [formulaSize]

theorem tensorLeftSmaller {context : List Ty} (A B : Formula N context) :
    formulaSize A < formulaSize (Formula.tensor A B) := by
  simp [formulaSize]
  omega

theorem tensorRightSmaller {context : List Ty} (A B : Formula N context) :
    formulaSize B < formulaSize (Formula.tensor A B) := by
  simp [formulaSize]
  omega

theorem lolliLeftSmaller {context : List Ty} (A B : Formula N context) :
    formulaSize A < formulaSize (Formula.lolli A B) := by
  simp [formulaSize]
  omega

theorem lolliRightSmaller {context : List Ty} (A B : Formula N context) :
    formulaSize B < formulaSize (Formula.lolli A B) := by
  simp [formulaSize]
  omega

theorem conjLeftSmaller {context : List Ty} (A B : Formula N context) :
    formulaSize A < formulaSize (Formula.conj A B) := by
  simp [formulaSize]
  omega

theorem conjRightSmaller {context : List Ty} (A B : Formula N context) :
    formulaSize B < formulaSize (Formula.conj A B) := by
  simp [formulaSize]
  omega

theorem plusLeftSmaller {context : List Ty} (A B : Formula N context) :
    formulaSize A < formulaSize (Formula.plus A B) := by
  simp [formulaSize]
  omega

theorem plusRightSmaller {context : List Ty} (A B : Formula N context) :
    formulaSize B < formulaSize (Formula.plus A B) := by
  simp [formulaSize]
  omega

abbrev Context (N : List Ty) (G : List Ty) := List (Formula N G)
abbrev FormulaContext := Context

def weakenFormula {context : List Ty} (sort : Ty) (A : Formula N context) :
    Formula N (sort :: context) :=
  substituteFormula (weakeningSubstitution sort) A

def weakenContext {context : List Ty} (sort : Ty) (Gamma : Context N context) :
    Context N (sort :: context) := Gamma.map (weakenFormula sort)

theorem instantiateWeakenFormula {context : List Ty} (sort : Ty)
    (term : Term context sort) (body : Formula N context) :
    substituteFormula (instantiateSubstitution sort term) (weakenFormula sort body) = body := by
  unfold weakenFormula
  rw [substituteFormulaComposition]
  have hcomp : composeSubstitution (weakeningSubstitution sort)
      (instantiateSubstitution sort term) = identitySubstitution context := by
    funext ty index typed
    change instantiateSubstitution sort term ty index.succ (by simpa using typed) =
      Term.var index typed
    rw [instantiateSubstitutionSucc sort term index typed]
  rw [hcomp, substituteFormulaIdentity]

def Reusable {G} (Gamma : Context N G) : Prop :=
  forall A, List.Mem A Gamma -> Exists fun B => A = Formula.bang B

end Lucifer.Nominal.Scoped
