import Lucifer.Nominal.Scoped.Derivation
import Lucifer.Nominal.Scoped.Environment
import Lucifer.Nominal.Environment

namespace Lucifer.Nominal.Scoped
open FirstOrder
variable {N : List Ty}

abbrev Model := Linear.Model

def interp (M : Model N) {context : List Ty} :
    Formula N context -> Environment M.base context -> M.resources.pcm.Pred
  | .atom p args, env => M.predicate p (fun i => evaluate (args i) env)
  | .equal t u, env => fun r => M.resources.discard r /\ evaluate t env = evaluate u env
  | .fresh s allowed n t, env => fun r => M.resources.discard r /\ Exists fun a =>
      evaluate n env = (M.domains s allowed).atom a /\
        Outside a ((M.domains s allowed).names _ (evaluate t env))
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

  | .nabla s allowed body, env => fun r =>
      Cofinite (fun a => interp M body (extendEnvironment s ((M.domains s allowed).atom a) env) r)

theorem interpStable (M : Model N) {context : List Ty} :
    forall (f : Formula N context) (env : Environment M.base context),
      M.resources.Stable (interp M f env) := by
  intro f
  induction f with
  | atom p args =>
    intro env
    exact M.predicateStable p (fun i => evaluate (args i) env)
  | equal _ _ | fresh _ _ _ _ =>
    intro env x y r j d h
    exact .intro (M.resources.combine j d h.1) h.2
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

  | nabla s allowed body ih =>
    intro env x y r j d h
    let .intro E he := h
    exact .intro E (fun a ha => ih _ j d (he a ha))

theorem interpSubstitution (M : Model N) {source target : List Ty}
    (sigma : Substitution source target) (env : Environment M.base target) :
    forall (f : Formula N source),
      interp M (substituteFormula sigma f) env =
        interp M f (substituteEnvironment sigma env) := by
  intro f
  induction f generalizing target env with
  | atom p args =>
    simp only [substituteFormula, interp]
    congr 1
    funext i
    exact evaluateSubstitution sigma env (args i)
  | equal _ _ | fresh _ _ _ _ => simp only [substituteFormula, interp, evaluateSubstitution]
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

  | nabla s allowed body ih =>
    simp only [substituteFormula, interp, ih, liftEnvironment]

def interpContext (M : Model N) {context : List Ty} :
    Context N context -> Environment M.base context -> M.resources.pcm.Pred
  | [], _ => M.resources.discard
  | A :: Gamma, env => M.resources.pcm.star (interp M A env) (interpContext M Gamma env)

def Valid {context : List Ty} (hist : History N context) (Gamma : Context N context) (C : Formula N context) : Prop :=
  forall (M : Model N) (env : Environment M.base context), History.Legal M hist env ->
    forall (r : M.resources.pcm.Resource),
    interpContext M Gamma env r -> interp M C env r

theorem interpContextSubstitution (M : Model N) {source target : List Ty}
    (sigma : Substitution source target) (env : Environment M.base target) :
    forall (Gamma : Context N source),
      interpContext M (Gamma.map (substituteFormula sigma)) env =
        interpContext M Gamma (substituteEnvironment sigma env) := by
  intro Gamma
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    simp only [List.map_cons, interpContext]
    rw [interpSubstitution, ih]

theorem weakenContextInterp (M : Model N) {context : List Ty} (Gamma : Context N context)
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





theorem interpContextStable (M : Model N) {context : List Ty} :
    forall (Gamma : Context N context) (env : Environment M.base context),
      M.resources.Stable (interpContext M Gamma env) := by
  intro Gamma
  induction Gamma with
  | nil => intro env; exact M.resources.discardPersistent.stable
  | cons A Gamma ih =>
    intro env
    exact M.resources.stableStar (interpStable M A env)


theorem interpContextAppend (M : Model N) {context : List Ty} (Gamma Delta : Context N context)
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


theorem interpContextPerm (M : Model N) {context : List Ty} {Gamma Delta : Context N context}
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




theorem interpContextSingleton (M : Model N) {context : List Ty}
    (A : Formula N context) (env : Environment M.base context) :
    interpContext M [A] env = interp M A env := by
  change M.resources.pcm.star (interp M A env) M.resources.discard = interp M A env
  rw [M.resources.pcm.star_comm]
  exact M.resources.discardStar (interpStable M A env)





theorem instantiateEnvironment (M : Model N) {context : List Ty} (sort : Ty)
    (term : Term context sort) (env : Environment M.base context) :
    substituteEnvironment (instantiateSubstitution sort term) env =
      extendEnvironment sort (evaluate term env) env := by
  funext i
  cases i using Fin.cases <;> rfl

theorem interpInstantiate (M : Model N) {context : List Ty} (sort : Ty)
    (term : Term context sort) (body : Formula N (sort :: context))
    (env : Environment M.base context) :
    interp M (instantiate sort term body) env =
      interp M body (extendEnvironment sort (evaluate term env) env) := by
  unfold instantiate
  rw [interpSubstitution, instantiateEnvironment]





theorem weakenFormulaInterp (M : Model N) {context : List Ty} (A : Formula N context)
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

theorem interpContextPersistent (M : Model N) {context : List Ty}
    (Gamma : Context N context) (env : Environment M.base context)
    (reusable : Reusable Gamma) : M.resources.Persistent (interpContext M Gamma env) := by
  induction Gamma with
  | nil => exact M.resources.discardPersistent
  | cons A Gamma ih =>
    have hA := reusable A (List.Mem.head Gamma)
    cases hA with
    | intro B hAB =>
      subst A
      exact M.resources.persistentStar (M.resources.bangPersistent _) (ih (fun X h => reusable X (List.Mem.tail _ h)))

end Lucifer.Nominal.Scoped
