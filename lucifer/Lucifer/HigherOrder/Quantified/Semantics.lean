import Lucifer.HigherOrder.Quantified.Derivation
import Lucifer.HigherOrder.Linear.Semantics

namespace Lucifer.HigherOrder.Quantified

variable {S : Signature} {p : Ty S.arity}

abbrev ResourceInterpretation := Linear.ResourceInterpretation

/-- Full simple-type domains; quantifiers retain the same resource. -/
def interp (M : ResourceInterpretation S p) {G : List (Ty S.arity)} :
    Formula S p G -> Environment M.terms G -> M.resources.pcm.Pred
  | .atom a, env => (M.atomVal env a).val
  | .one, _ => M.resources.discard
  | .tensor A B, env => M.resources.pcm.star (interp M A env) (interp M B env)
  | .lolli A B, env => M.resources.pcm.wand (interp M A env) (interp M B env)
  | .conj A B, env => fun r => interp M A env r /\ interp M B env r
  | .plus A B, env => fun r => interp M A env r \/ interp M B env r
  | .top, _ => fun _ => True
  | .zero, _ => fun _ => False
  | .bang A, env => M.resources.bang (interp M A env)
  | .all _ A, env => fun r => forall v, interp M A (env.extend v) r
  | .ex _ A, env => fun r => exists v, interp M A (env.extend v) r

theorem interpStable (M : ResourceInterpretation S p) {G : List (Ty S.arity)}
    (A : Formula S p G) (env : Environment M.terms G) : M.resources.Stable (interp M A env) := by
  induction A with
  | atom a => exact (M.atomVal env a).property
  | one => exact M.resources.discardPersistent.stable
  | tensor A B ih jh => exact M.resources.stableStar (ih env)
  | lolli A B ih jh => exact M.resources.stableWand (jh env)
  | conj A B ih jh => exact fun j d h => .intro (ih env j d h.1) (jh env j d h.2)
  | plus A B ih jh =>
    intro x y r j d h
    exact h.elim (fun h => .inl (ih env j d h)) (fun h => .inr (jh env j d h))
  | top => exact fun _ _ _ => True.intro
  | zero => exact fun _ _ h => h.elim
  | bang A ih => exact (M.resources.bangPersistent _).stable
  | all s A ih => exact fun j d h v => ih (env.extend v) j d (h v)
  | ex s A ih =>
    intro x y r j d h
    let .intro v hv := h
    exact Exists.intro v (ih (env.extend v) j d hv)

def substituteEnvironment {M : Model S} {G H : List (Ty S.arity)}
    (sigma : Substitution S G H) (env : Environment M H) : Environment M G :=
  fun v => eval M (sigma v) env

theorem liftEnvironment (M : ResourceInterpretation S p) {G H : List (Ty S.arity)}
    (sigma : Substitution S G H) (env : Environment M.terms H) (s : Ty S.arity)
    (value : M.terms.types.interp s) :
    (substituteEnvironment (liftSubstitution s sigma) (env.extend value) : Environment M.terms (s :: G)) =
      (Environment.extend (substituteEnvironment sigma env) value : Environment M.terms (s :: G)) := by
  funext B v
  cases v with
  | here => rfl
  | there v => exact evalWeaken M.terms (sigma v) env value

theorem interpSubstitution (M : ResourceInterpretation S p) {G H : List (Ty S.arity)}
    (sigma : Substitution S G H) (env : Environment M.terms H) (A : Formula S p G) :
    interp M (substituteFormula sigma A) env = interp M A (substituteEnvironment sigma env) := by
  induction A generalizing H with
  | atom a => exact congrArg Subtype.val (Linear.atomValSubstitution M sigma a env)
  | one | top | zero => rfl
  | tensor A B ih jh | lolli A B ih jh | conj A B ih jh | plus A B ih jh =>
    simp only [substituteFormula, interp, ih, jh]
  | bang A ih => simp only [substituteFormula, interp, ih]
  | all s A ih | ex s A ih =>
    simp only [substituteFormula, interp, ih, liftEnvironment]

def interpContext (M : ResourceInterpretation S p) {G : List (Ty S.arity)} :
    Context S p G -> Environment M.terms G -> M.resources.pcm.Pred
  | [], _ => M.resources.discard
  | A :: Gamma, env => M.resources.pcm.star (interp M A env) (interpContext M Gamma env)

def Valid {G : List (Ty S.arity)} (Gamma : Context S p G) (C : Formula S p G) : Prop :=
  forall (M : ResourceInterpretation S p) (env : Environment M.terms G) r,
    interpContext M Gamma env r -> interp M C env r

theorem interpContextSubstitution (M : ResourceInterpretation S p) {source target : List (Ty S.arity)}
    (sigma : Substitution S source target) (env : Environment M.terms target) :
    forall (Gamma : Context S p source),
      interpContext M (Gamma.map (substituteFormula sigma)) env =
        interpContext M Gamma (substituteEnvironment sigma env) := by
  intro Gamma
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    simp only [List.map_cons, interpContext]
    rw [interpSubstitution, ih]

theorem weakenContextInterp (M : ResourceInterpretation S p) {context : List (Ty S.arity)} (Gamma : Context S p context)
    (env : Environment M.terms context) (sort : Ty S.arity) (value : M.terms.types.interp sort) :
    interpContext M (weakenContext sort Gamma) (env.extend value) =
      interpContext M Gamma env := by
  have h := interpContextSubstitution M (weakeningSubstitution sort)
    (env.extend value) Gamma
  have envEq : (substituteEnvironment (weakeningSubstitution sort)
      (env.extend value) : Environment M.terms context) = (env : Environment M.terms context) := by
    funext B v
    rfl
  rw [envEq] at h
  change interpContext M (Gamma.map (substituteFormula (weakeningSubstitution sort)))
    (env.extend value) = interpContext M Gamma env
  exact h


theorem interpContextStable (M : ResourceInterpretation S p) {context : List (Ty S.arity)} :
    forall (Gamma : Context S p context) (env : Environment M.terms context),
      M.resources.Stable (interpContext M Gamma env) := by
  intro Gamma
  induction Gamma with
  | nil => intro env; exact M.resources.discardPersistent.stable
  | cons A Gamma ih =>
    intro env
    exact M.resources.stableStar (interpStable M A env)


theorem interpContextAppend (M : ResourceInterpretation S p) {context : List (Ty S.arity)} (Gamma Delta : Context S p context)
    (env : Environment M.terms context) :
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


theorem interpContextPerm (M : ResourceInterpretation S p) {context : List (Ty S.arity)} {Gamma Delta : Context S p context}
    (env : Environment M.terms context) (perm : Gamma.Perm Delta) :
    interpContext M Gamma env = interpContext M Delta env := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [interpContext, ih]
  | swap A B Gamma =>
    simp only [interpContext]
    rw [<- M.resources.pcm.star_assoc, M.resources.pcm.star_comm (interp M B env),
      M.resources.pcm.star_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2


theorem interpContextSingleton (M : ResourceInterpretation S p) {context : List (Ty S.arity)}
    (A : Formula S p context) (env : Environment M.terms context) :
    interpContext M [A] env = interp M A env := by
  change M.resources.pcm.star (interp M A env) M.resources.discard = interp M A env
  rw [M.resources.pcm.star_comm]
  exact M.resources.discardStar (interpStable M A env)


theorem instantiateEnvironment (M : ResourceInterpretation S p) {context : List (Ty S.arity)} (sort : Ty S.arity)
    (term : Term S context sort) (env : Environment M.terms context) :
    (substituteEnvironment (instantiateSubstitution sort term) env : Environment M.terms (sort :: context)) =
      (env.extend (eval M.terms term env) : Environment M.terms (sort :: context)) := by
  funext B v
  cases v <;> rfl

theorem interpInstantiate (M : ResourceInterpretation S p) {context : List (Ty S.arity)} (sort : Ty S.arity)
    (term : Term S context sort) (body : Formula S p (sort :: context))
    (env : Environment M.terms context) :
    interp M (instantiate sort term body) env =
      interp M body (env.extend (eval M.terms term env)) := by
  unfold instantiate
  rw [interpSubstitution, instantiateEnvironment]


theorem weakenFormulaInterp (M : ResourceInterpretation S p) {context : List (Ty S.arity)} (A : Formula S p context)
    (env : Environment M.terms context) (sort : Ty S.arity) (value : M.terms.types.interp sort) :
    interp M (weakenFormula sort A) (env.extend value) = interp M A env := by
  have h := interpSubstitution M (weakeningSubstitution sort)
    (env.extend value) A
  have envEq : (substituteEnvironment (weakeningSubstitution sort)
      (env.extend value) : Environment M.terms context) = (env : Environment M.terms context) := by
    funext B v
    rfl
  rw [envEq] at h
  change interp M (substituteFormula (weakeningSubstitution sort) A)
    (env.extend value) = interp M A env
  exact h


theorem interpContextPersistent (M : ResourceInterpretation S p) {context : List (Ty S.arity)}
    (Gamma : Context S p context) (env : Environment M.terms context)
    (reusable : Reusable Gamma) : M.resources.Persistent (interpContext M Gamma env) := by
  induction Gamma with
  | nil => exact M.resources.discardPersistent
  | cons A Gamma ih =>
    have hA := reusable A (List.Mem.head Gamma)
    cases hA with
    | intro B hAB =>
      subst A
      exact M.resources.persistentStar (M.resources.bangPersistent _) (ih (fun X h => reusable X (List.Mem.tail _ h)))

end Lucifer.HigherOrder.Quantified
