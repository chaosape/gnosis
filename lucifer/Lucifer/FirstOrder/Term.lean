import Lucifer.Semantics.Resource
/-! Intrinsically typed first-order terms and formulas. -/
namespace Lucifer.FirstOrder

abbrev Ty := Nat

structure FunctionSymbol where
  arity : Nat
  domain : Fin arity -> Ty
  result : Ty

inductive Term : List Ty -> Ty -> Type where
  | var {context : List Ty} {sort : Ty} (index : Fin context.length)
      (typed : context[index] = sort) : Term context sort
  | apply {context : List Ty} (f : FunctionSymbol)
      (arguments : (i : Fin f.arity) -> Term context (f.domain i)) :
      Term context f.result

structure PredicateSymbol where
  arity : Nat
  domain : Fin arity -> Ty

inductive Formula : List Ty -> Type where
  | atom {context} (p : PredicateSymbol)
      (arguments : (i : Fin p.arity) -> Term context (p.domain i)) : Formula context
  | tensor {context} (a b : Formula context) : Formula context
  | lolli {context} (a b : Formula context) : Formula context
  | conj {context} (a b : Formula context) : Formula context
  | plus {context} (a b : Formula context) : Formula context
  | one {context} : Formula context
  | top {context} : Formula context
  | zero {context} : Formula context
  | bang {context} (a : Formula context) : Formula context
  | all {context} (sort : Ty) (body : Formula (sort :: context)) : Formula context
  | ex {context} (sort : Ty) (body : Formula (sort :: context)) : Formula context

def formulaSize {context : List Ty} : Formula context -> Nat
  | .atom _ _ => 1
  | .tensor a b | .lolli a b | .conj a b | .plus a b => 1 + formulaSize a + formulaSize b
  | .one | .top | .zero => 1
  | .bang a => 1 + formulaSize a
  | .all _ body | .ex _ body => 1 + formulaSize body

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

def renameTerm {source target : List Ty}
    (rho : Fin source.length -> Fin target.length)
    (preserves : forall i, target[rho i] = source[i]) :
    {sort : Ty} -> Term source sort -> Term target sort
  | _, .var i typed => .var (rho i) (by rw [preserves i, typed])
  | _, .apply f args => .apply f (fun i => renameTerm rho preserves (args i))

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

def idRenaming {context : List Ty} : Fin context.length -> Fin context.length := id

theorem renameIdentity {context : List Ty} {sort : Ty} (t : Term context sort) :
    renameTerm idRenaming (fun _ => rfl) t = t := by
  induction t with
  | var i typed => rfl
  | apply f args ih =>
    simp only [renameTerm]
    congr 1
    funext i
    exact ih i

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

def weakenIndex {context : List Ty} (extra : Ty) :
    Fin context.length -> Fin (extra :: context).length := fun i => i.succ

theorem weakenIndexPreserves {context : List Ty} (extra : Ty) (i : Fin context.length) :
    (extra :: context)[weakenIndex extra i] = context[i] := by
  rfl

def weaken {context : List Ty} (extra : Ty) {sort : Ty} (t : Term context sort) :
    Term (extra :: context) sort :=
  renameTerm (weakenIndex extra) (weakenIndexPreserves extra) t


end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

abbrev Substitution (source target : List Ty) :=
  (sort : Ty) -> (index : Fin source.length) ->
    source[index] = sort -> Term target sort

def substitute {source target : List Ty} (sigma : Substitution source target) :
    {sort : Ty} -> Term source sort -> Term target sort
  | _, .var i typed => sigma _ i typed
  | _, .apply f args => .apply f (fun i => substitute sigma (args i))

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

def liftSubstitution {source target : List Ty} (sort : Ty)
    (sigma : Substitution source target) : Substitution (sort :: source) (sort :: target) :=
  fun ty => Fin.cases
    (motive := fun i => (sort :: source)[i] = ty -> Term (sort :: target) ty)
    (fun h => .var (Fin.mk 0 (by simp)) h)
    (fun i h => weaken sort (sigma ty i (by simpa using h)))

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

def substituteFormula {source target : List Ty} (sigma : Substitution source target) :
    Formula source -> Formula target
  | .atom p args => .atom p (fun i => substitute sigma (args i))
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

def identitySubstitution (context : List Ty) : Substitution context context :=
  fun _ty i h => .var i h

theorem substituteTermIdentity {context : List Ty} {sort : Ty} (t : Term context sort) :
    substitute (identitySubstitution context) t = t := by
  induction t with
  | var i h => rfl
  | apply f args ih =>
    simp only [substitute]
    congr 1
    funext i
    exact ih i

theorem liftIdentity (context : List Ty) (sort : Ty) :
    liftSubstitution sort (identitySubstitution context) = identitySubstitution (sort :: context) := by
  funext ty i h
  induction i using Fin.cases with
  | zero =>
    simp at h
    subst ty
    rfl
  | succ j => rfl


theorem substituteFormulaIdentity {context : List Ty} (f : Formula context) :
    substituteFormula (identitySubstitution context) f = f := by
  induction f with
  | atom p args =>
    simp only [substituteFormula]
    congr 1
    funext i
    exact substituteTermIdentity (args i)
  | tensor a b iha ihb | lolli a b iha ihb | conj a b iha ihb | plus a b iha ihb =>
    simp [substituteFormula, iha, ihb]
  | one | top | zero => rfl
  | bang a ih => simp [substituteFormula, ih]
  | all s body ih => simpa [substituteFormula, liftIdentity] using ih
  | ex s body ih => simpa [substituteFormula, liftIdentity] using ih

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

def composeSubstitution {source middle target : List Ty}
    (sigma : Substitution source middle) (tau : Substitution middle target) :
    Substitution source target :=
  fun sort i h => substitute tau (sigma sort i h)

theorem substituteComposition {source middle target : List Ty}
    (sigma : Substitution source middle) (tau : Substitution middle target) :
    forall {sort : Ty} (t : Term source sort),
      substitute tau (substitute sigma t) =
        substitute (composeSubstitution sigma tau) t := by
  intro sort t
  induction t with
  | var i h => rfl
  | apply f args ih =>
    simp only [substitute]
    congr 1
    funext i
    exact ih i

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem substituteWeaken {source target : List Ty} (sigma : Substitution source target)
    (extra : Ty) {sort : Ty} (t : Term source sort) :
    substitute (liftSubstitution extra sigma) (weaken extra t) =
      weaken extra (substitute sigma t) := by
  induction t with
  | var i h => rfl
  | apply f args ih =>
    simp only [weaken, renameTerm, substitute]
    congr 1
    funext i
    exact ih i

theorem liftComposition {source middle target : List Ty}
    (sort : Ty) (sigma : Substitution source middle) (tau : Substitution middle target) :
    liftSubstitution sort (composeSubstitution sigma tau) =
      composeSubstitution (liftSubstitution sort sigma) (liftSubstitution sort tau) := by
  funext ty i h
  cases i using Fin.cases with
  | zero =>
    simp at h
    subst ty
    rfl
  | succ j =>
    change source[j] = ty at h
    change weaken sort (substitute tau (sigma ty j h)) =
      substitute (liftSubstitution sort tau) (weaken sort (sigma ty j h))
    exact (substituteWeaken tau sort (sigma ty j h)).symm

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem substituteFormulaComposition {source middle target : List Ty}
    (sigma : Substitution source middle) (tau : Substitution middle target)
    (f : Formula source) :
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

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

def instantiateSubstitution {context : List Ty} (sort : Ty)
    (term : Term context sort) : Substitution (sort :: context) context :=
  fun ty => Fin.cases
    (motive := fun i => (sort :: context)[i] = ty -> Term context ty)
    (fun h => cast (congrArg (Term context) h) term)
    (fun i h => cast (congrArg (Term context) h) (.var i (by simp)))

theorem instantiateSubstitutionZero {context : List Ty} (sort : Ty)
    (term : Term context sort) :
    instantiateSubstitution sort term sort 0 rfl = term := by
  unfold instantiateSubstitution
  rw [Fin.cases_zero]
  rfl

theorem instantiateSubstitutionSucc {context : List Ty} (sort : Ty)
    (term : Term context sort) {ty : Ty} (index : Fin context.length)
    (typed : context[index] = ty) :
    instantiateSubstitution sort term ty index.succ (by simpa using typed) =
      Term.var index typed := by
  unfold instantiateSubstitution
  rw [Fin.cases_succ]
  cases typed
  rfl

def freshTerm {context : List Ty} (sort : Ty) : Term (sort :: context) sort :=
  Term.var (Fin.mk 0 (by
    change 0 < Nat.succ context.length
    exact Nat.zero_lt_succ _)) rfl

theorem liftSubstitutionZero {source target : List Ty} (sort : Ty)
    (sigma : Substitution source target) :
    liftSubstitution sort sigma sort 0 rfl = freshTerm sort := by
  unfold liftSubstitution freshTerm
  rw [Fin.cases_zero]

@[simp] theorem substituteFreshTerm {source target : List Ty} (sort : Ty)
    (sigma : Substitution source target) :
    substitute (liftSubstitution sort sigma) (freshTerm sort) = freshTerm sort := by
  change liftSubstitution sort sigma sort 0 rfl = freshTerm sort
  exact liftSubstitutionZero sort sigma

theorem liftSubstitutionSucc {source target : List Ty} (sort : Ty)
    (sigma : Substitution source target) {ty : Ty} (index : Fin source.length)
    (typed : source[index] = ty) :
    liftSubstitution sort sigma ty index.succ (by simpa using typed) =
      weaken sort (sigma ty index typed) := by
  unfold liftSubstitution
  rw [Fin.cases_succ]

theorem instantiateWeakenTerm {context : List Ty} (sort : Ty)
    (witness : Term context sort) {ty : Ty} (term : Term context ty) :
    substitute (instantiateSubstitution sort witness) (weaken sort term) = term := by
  induction term with
  | var index typed =>
    cases typed
    simp only [substitute, weaken, renameTerm]
    change instantiateSubstitution sort witness context[index] index.succ _ = _
    rw [instantiateSubstitutionSucc sort witness index rfl]
  | apply f arguments ih =>
    simp only [substitute, weaken, renameTerm]
    congr 1
    funext i
    exact ih i

theorem substitutionInstantiateComposition {source target : List Ty}
    (sigma : Substitution source target) (sort : Ty) (term : Term source sort) :
    composeSubstitution (instantiateSubstitution sort term) sigma =
      composeSubstitution (liftSubstitution sort sigma)
        (instantiateSubstitution sort (substitute sigma term)) := by
  funext ty index typed
  cases index using Fin.cases with
  | zero =>
    have hsort : sort = ty := by simpa using typed
    subst ty
    change substitute sigma (instantiateSubstitution sort term sort 0 rfl) =
      substitute (instantiateSubstitution sort (substitute sigma term))
        (liftSubstitution sort sigma sort 0 rfl)
    rw [instantiateSubstitutionZero, liftSubstitutionZero]
    change instantiateSubstitution sort (substitute sigma term) sort 0 rfl =
      substitute sigma term
    exact instantiateSubstitutionZero sort (substitute sigma term)
  | succ index =>
    have hindex : source[index] = ty := by simpa using typed
    dsimp only [composeSubstitution]
    rw [instantiateSubstitutionSucc sort term index hindex,
      liftSubstitutionSucc sort sigma index hindex,
      instantiateWeakenTerm sort (substitute sigma term)]
    rfl

def instantiate {context : List Ty} (sort : Ty) (term : Term context sort)
    (body : Formula (sort :: context)) : Formula context :=
  substituteFormula (instantiateSubstitution sort term) body

theorem substituteInstantiate {source target : List Ty} (sigma : Substitution source target)
    (sort : Ty) (term : Term source sort) (body : Formula (sort :: source)) :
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

theorem substituteFormulaSize {source : List Ty} {A : Formula source} :
    forall {target : List Ty} (sigma : Substitution source target),
      formulaSize (substituteFormula sigma A) = formulaSize A := by
  induction A with
  | atom => intro target sigma; rfl
  | tensor _ _ ihA ihB => intro target sigma; simp [formulaSize, substituteFormula, ihA sigma, ihB sigma]
  | lolli _ _ ihA ihB => intro target sigma; simp [formulaSize, substituteFormula, ihA sigma, ihB sigma]
  | conj _ _ ihA ihB => intro target sigma; simp [formulaSize, substituteFormula, ihA sigma, ihB sigma]
  | plus _ _ ihA ihB => intro target sigma; simp [formulaSize, substituteFormula, ihA sigma, ihB sigma]
  | one | top | zero => intro target sigma; rfl
  | bang _ ih => intro target sigma; simp [formulaSize, substituteFormula, ih sigma]
  | all sort body ih => intro target sigma; simp [formulaSize, substituteFormula, ih (liftSubstitution sort sigma)]
  | ex sort body ih => intro target sigma; simp [formulaSize, substituteFormula, ih (liftSubstitution sort sigma)]

theorem instantiateFormulaSize {context : List Ty} (sort : Ty)
    (term : Term context sort) (body : Formula (sort :: context)) :
    formulaSize (instantiate sort term body) = formulaSize body := by
  unfold instantiate
  exact substituteFormulaSize (instantiateSubstitution sort term)

theorem instantiateSmallerThanQuantifier {context : List Ty} (sort : Ty)
    (term : Term context sort) (body : Formula (sort :: context)) :
    formulaSize (instantiate sort term body) < formulaSize (Formula.all sort body) := by
  rw [instantiateFormulaSize]
  simp [formulaSize]

theorem instantiateSmallerThanExistential {context : List Ty} (sort : Ty)
    (term : Term context sort) (body : Formula (sort :: context)) :
    formulaSize (instantiate sort term body) < formulaSize (Formula.ex sort body) := by
  rw [instantiateFormulaSize]
  simp [formulaSize]

theorem tensorLeftSmaller {context : List Ty} (A B : Formula context) :
    formulaSize A < formulaSize (Formula.tensor A B) := by
  simp [formulaSize]
  omega

theorem tensorRightSmaller {context : List Ty} (A B : Formula context) :
    formulaSize B < formulaSize (Formula.tensor A B) := by
  simp [formulaSize]
  omega

theorem lolliLeftSmaller {context : List Ty} (A B : Formula context) :
    formulaSize A < formulaSize (Formula.lolli A B) := by
  simp [formulaSize]
  omega

theorem lolliRightSmaller {context : List Ty} (A B : Formula context) :
    formulaSize B < formulaSize (Formula.lolli A B) := by
  simp [formulaSize]
  omega

theorem conjLeftSmaller {context : List Ty} (A B : Formula context) :
    formulaSize A < formulaSize (Formula.conj A B) := by
  simp [formulaSize]
  omega

theorem conjRightSmaller {context : List Ty} (A B : Formula context) :
    formulaSize B < formulaSize (Formula.conj A B) := by
  simp [formulaSize]
  omega

theorem plusLeftSmaller {context : List Ty} (A B : Formula context) :
    formulaSize A < formulaSize (Formula.plus A B) := by
  simp [formulaSize]
  omega

theorem plusRightSmaller {context : List Ty} (A B : Formula context) :
    formulaSize B < formulaSize (Formula.plus A B) := by
  simp [formulaSize]
  omega


end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

structure Structure where
  Carrier : Ty -> Type
  function : (f : FunctionSymbol) -> ((i : Fin f.arity) -> Carrier (f.domain i)) -> Carrier f.result

abbrev Environment (M : Structure) (context : List Ty) :=
  (i : Fin context.length) -> M.Carrier context[i]

def evaluate {M : Structure} {context : List Ty} :
    {sort : Ty} -> Term context sort -> Environment M context -> M.Carrier sort
  | _, .var i typed => fun env => cast (congrArg M.Carrier typed) (env i)
  | _, .apply f args => fun env => M.function f (fun i => evaluate (args i) env)

def substituteEnvironment {M : Structure} {source target : List Ty}
    (sigma : Substitution source target) (env : Environment M target) : Environment M source :=
  fun i => evaluate (sigma source[i] i rfl) env

theorem evaluateSubstitution {M : Structure} {source target : List Ty}
    (sigma : Substitution source target) (env : Environment M target) :
    forall {sort : Ty} (t : Term source sort),
      evaluate (substitute sigma t) env = evaluate t (substituteEnvironment sigma env) := by
  intro sort t
  induction t with
  | var i typed =>
    cases typed
    rfl
  | apply f args ih =>
    simp only [substitute, evaluate]
    congr 1
    funext i
    exact ih i

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

abbrev ResourceEnv (R : Lucifer.ResourceModel) := R.pcm.Pred

structure FOModel where
  resources : Lucifer.ResourceModel
  base : Structure
  predicate : (p : PredicateSymbol) ->
    ((i : Fin p.arity) -> base.Carrier (p.domain i)) -> resources.pcm.Pred
  predicateStable : forall p args, resources.Stable (predicate p args)

def extendEnvironment {M : Structure} {context : List Ty} (sort : Ty)
    (value : M.Carrier sort) (env : Environment M context) : Environment M (sort :: context) :=
  Fin.cases value env


def interp (M : FOModel) {context : List Ty} :
    Formula context -> Environment M.base context -> M.resources.pcm.Pred
  | .atom p args, env => M.predicate p (fun i => evaluate (args i) env)
  | .tensor a b, env => M.resources.pcm.star (interp M a env) (interp M b env)
  | .lolli a b, env => M.resources.pcm.wand (interp M a env) (interp M b env)
  | .conj a b, env => fun r => And (interp M a env r) (interp M b env r)
  | .plus a b, env => fun r => Or (interp M a env r) (interp M b env r)
  | .one, _ => M.resources.discard
  | .top, _ => fun _ => True
  | .zero, _ => fun _ => False
  | .bang a, env => M.resources.bang (interp M a env)
  | .all s body, env => fun r => forall v, interp M body (extendEnvironment s v env) r
  | .ex s body, env => fun r => exists v, interp M body (extendEnvironment s v env) r

theorem interpStable (M : FOModel) {context : List Ty} :
    forall (f : Formula context) (env : Environment M.base context),
      M.resources.Stable (interp M f env) := by
  intro f
  induction f with
  | atom p args =>
    intro env
    exact M.predicateStable p (fun i => evaluate (args i) env)
  | tensor a b iha ihb => intro env; exact M.resources.stableStar (iha env)
  | lolli a b iha ihb => intro env; exact M.resources.stableWand (ihb env)
  | conj a b iha ihb =>
    intro env x y r j d h
    exact And.intro (iha env j d h.1) (ihb env j d h.2)
  | plus a b iha ihb =>
    intro env x y r j d h
    cases h with
    | inl ha => exact Or.inl (iha env j d ha)
    | inr hb => exact Or.inr (ihb env j d hb)
  | one => intro env; exact M.resources.discardPersistent.stable
  | top => intro env x y r j d h; trivial
  | zero => intro env x y r j d h; exact h.elim
  | bang a ih => intro env; exact (M.resources.bangPersistent _).stable
  | all s body ih =>
    intro env x y r j d h
    intro v
    exact ih (extendEnvironment s v env) j d (h v)
  | ex s body ih =>
    intro env x y r j d h
    cases h with | intro v hv =>
    exact Exists.intro v (ih (extendEnvironment s v env) j d hv)

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem evaluateWeaken (M : Structure) {context : List Ty} (extra : Ty)
    (env : Environment M (extra :: context)) {sort : Ty} (t : Term context sort) :
    evaluate (weaken extra t) env = evaluate t (fun i => env i.succ) := by
  induction t with
  | var i typed => rfl
  | apply f args ih =>
    simp only [weaken, renameTerm, evaluate]
    congr 1
    funext i
    exact ih i

theorem liftEnvironment (M : FOModel) {source target : List Ty}
    (sigma : Substitution source target) (env : Environment M.base target) (sort : Ty)
    (value : M.base.Carrier sort) :
    substituteEnvironment (liftSubstitution sort sigma) (extendEnvironment sort value env) =
      extendEnvironment sort value (substituteEnvironment sigma env) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    simp only [substituteEnvironment, liftSubstitution, extendEnvironment]
    exact evaluateWeaken M.base sort (extendEnvironment sort value env) (sigma source[j] j rfl)



end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem interpSubstitution (M : FOModel) {source target : List Ty}
    (sigma : Substitution source target) (env : Environment M.base target) :
    forall (f : Formula source),
      interp M (substituteFormula sigma f) env =
        interp M f (substituteEnvironment sigma env) := by
  intro f
  induction f generalizing target env with
  | atom p args =>
    simp only [substituteFormula, interp]
    congr 1
    funext i
    exact evaluateSubstitution sigma env (args i)
  | tensor a b iha ihb | lolli a b iha ihb | conj a b iha ihb | plus a b iha ihb =>
    simp [substituteFormula, interp, iha, ihb]
  | one | top | zero => rfl
  | bang a ih => simp [substituteFormula, interp, ih]
  | all s body ih =>
    funext r
    apply propext
    constructor
    case mp =>
      intro h v
      have hh := ih (liftSubstitution s sigma) (extendEnvironment s v env)
      rw [liftEnvironment] at hh
      exact (congrArg (fun P => P r) hh).mp (h v)
    case mpr =>
      intro h v
      have hh := ih (liftSubstitution s sigma) (extendEnvironment s v env)
      rw [liftEnvironment] at hh
      exact (congrArg (fun P => P r) hh).mpr (h v)
  | ex s body ih =>
    funext r
    apply propext
    constructor
    case mp =>
      intro h
      cases h with
      | intro v hv =>
        have hh := ih (liftSubstitution s sigma) (extendEnvironment s v env)
        rw [liftEnvironment] at hh
        exact Exists.intro v ((congrArg (fun P => P r) hh).mp hv)
    case mpr =>
      intro h
      cases h with
      | intro v hv =>
        have hh := ih (liftSubstitution s sigma) (extendEnvironment s v env)
        rw [liftEnvironment] at hh
        exact Exists.intro v ((congrArg (fun P => P r) hh).mpr hv)

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

abbrev FormulaContext (G : List Ty) := List (Formula G)

def interpContext (M : FOModel) {context : List Ty} :
    FormulaContext context -> Environment M.base context -> M.resources.pcm.Pred
  | [], _ => M.resources.discard
  | A :: Gamma, env => M.resources.pcm.star (interp M A env) (interpContext M Gamma env)

def Valid {context : List Ty} (Gamma : FormulaContext context) (C : Formula context) : Prop :=
  forall (M : FOModel) (env : Environment M.base context) (r : M.resources.pcm.Resource),
    interpContext M Gamma env r -> interp M C env r

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

def weakeningSubstitution {context : List Ty} (sort : Ty) :
    Substitution context (sort :: context) :=
  fun _ index typed => Term.var index.succ (by simpa using typed)

theorem substituteByWeakening {context : List Ty} (sort : Ty) {ty : Ty}
    (term : Term context ty) :
    substitute (weakeningSubstitution sort) term = weaken sort term := by
  induction term with
  | var index typed => rfl
  | apply f arguments ih =>
    simp only [substitute, weaken, renameTerm]
    congr 1
    funext i
    exact ih i

def weakenFormula {context : List Ty} (sort : Ty) (A : Formula context) :
    Formula (sort :: context) :=
  substituteFormula (weakeningSubstitution sort) A

def weakenContext {context : List Ty} (sort : Ty) (Gamma : FormulaContext context) :
    FormulaContext (sort :: context) := Gamma.map (weakenFormula sort)

theorem instantiateWeakenFormula {context : List Ty} (sort : Ty)
    (term : Term context sort) (body : Formula context) :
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


theorem interpContextSubstitution (M : FOModel) {source target : List Ty}
    (sigma : Substitution source target) (env : Environment M.base target) :
    forall (Gamma : FormulaContext source),
      interpContext M (Gamma.map (substituteFormula sigma)) env =
        interpContext M Gamma (substituteEnvironment sigma env) := by
  intro Gamma
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    simp only [List.map_cons, interpContext]
    rw [interpSubstitution, ih]

theorem weakenContextInterp (M : FOModel) {context : List Ty} (Gamma : FormulaContext context)
    (env : Environment M.base context) (sort : Ty) (value : M.base.Carrier sort) :
    interpContext M (weakenContext sort Gamma) (extendEnvironment sort value env) =
      interpContext M Gamma env := by
  have h := interpContextSubstitution M (weakeningSubstitution sort)
    (extendEnvironment sort value env) Gamma
  have envEq : substituteEnvironment (weakeningSubstitution sort)
      (extendEnvironment sort value env) = env := by
    funext i
    rfl
  rw [envEq] at h
  change interpContext M (Gamma.map (substituteFormula (weakeningSubstitution sort)))
    (extendEnvironment sort value env) = interpContext M Gamma env
  exact h

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem interpContextStable (M : FOModel) {context : List Ty} :
    forall (Gamma : FormulaContext context) (env : Environment M.base context),
      M.resources.Stable (interpContext M Gamma env) := by
  intro Gamma
  induction Gamma with
  | nil => intro env; exact M.resources.discardPersistent.stable
  | cons A Gamma ih =>
    intro env
    exact M.resources.stableStar (interpStable M A env)


theorem interpContextAppend (M : FOModel) {context : List Ty} (Gamma Delta : FormulaContext context)
    (env : Environment M.base context) :
    interpContext M (Gamma ++ Delta) env =
      M.resources.pcm.star (interpContext M Gamma env) (interpContext M Delta env) := by
  induction Gamma with
  | nil =>
    simp only [List.nil_append, interpContext]
    exact (M.resources.discardStar (interpContextStable M Delta env)).symm
  | cons A Gamma ih =>
    simp only [List.cons_append, interpContext]
    rw [ih]
    exact (M.resources.pcm.star_assoc _ _ _).symm


theorem interpContextPerm (M : FOModel) {context : List Ty} {Gamma Delta : FormulaContext context}
    (env : Environment M.base context) (perm : Gamma.Perm Delta) :
    interpContext M Gamma env = interpContext M Delta env := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [interpContext, ih]
  | swap A B Gamma =>
    simp only [interpContext]
    rw [<- M.resources.pcm.star_assoc, M.resources.pcm.star_comm (interp M B env),
      M.resources.pcm.star_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder
theorem interpContextSingleton (M : FOModel) {context : List Ty}
    (A : Formula context) (env : Environment M.base context) :
    interpContext M [A] env = interp M A env := by
  change M.resources.pcm.star (interp M A env) M.resources.discard = interp M A env
  rw [M.resources.pcm.star_comm]
  exact M.resources.discardStar (interpStable M A env)

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem instantiateEnvironment (M : FOModel) {context : List Ty} (sort : Ty)
    (term : Term context sort) (env : Environment M.base context) :
    substituteEnvironment (instantiateSubstitution sort term) env =
      extendEnvironment sort (evaluate term env) env := by
  funext i
  cases i using Fin.cases <;> rfl

theorem interpInstantiate (M : FOModel) {context : List Ty} (sort : Ty)
    (term : Term context sort) (body : Formula (sort :: context))
    (env : Environment M.base context) :
    interp M (instantiate sort term body) env =
      interp M body (extendEnvironment sort (evaluate term env) env) := by
  unfold instantiate
  rw [interpSubstitution, instantiateEnvironment]

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem weakenFormulaInterp (M : FOModel) {context : List Ty} (A : Formula context)
    (env : Environment M.base context) (sort : Ty) (value : M.base.Carrier sort) :
    interp M (weakenFormula sort A) (extendEnvironment sort value env) = interp M A env := by
  have h := interpSubstitution M (weakeningSubstitution sort)
    (extendEnvironment sort value env) A
  have envEq : substituteEnvironment (weakeningSubstitution sort)
      (extendEnvironment sort value env) = env := by
    funext i
    rfl
  rw [envEq] at h
  change interp M (substituteFormula (weakeningSubstitution sort) A)
    (extendEnvironment sort value env) = interp M A env
  exact h

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

def Reusable {context : List Ty} (Gamma : FormulaContext context) : Prop :=
  forall A, List.Mem A Gamma -> Exists fun B => A = Formula.bang B

theorem interpContextPersistent (M : FOModel) {context : List Ty}
    (Gamma : FormulaContext context) (env : Environment M.base context)
    (reusable : Reusable Gamma) : M.resources.Persistent (interpContext M Gamma env) := by
  induction Gamma with
  | nil => exact M.resources.discardPersistent
  | cons A Gamma ih =>
    have hA := reusable A (List.Mem.head Gamma)
    cases hA with
    | intro B hAB =>
      subst A
      exact M.resources.persistentStar (M.resources.bangPersistent _) (ih (fun X h => reusable X (List.Mem.tail _ h)))

end Lucifer.FirstOrder
