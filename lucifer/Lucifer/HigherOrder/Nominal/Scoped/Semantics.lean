import Lucifer.HigherOrder.Nominal.Scoped.Syntax
import Lucifer.HigherOrder.Nominal.Scoped.Environment
import Lucifer.Semantics.Resource

namespace Lucifer.HigherOrder.Nominal.Scoped
open Lucifer.Nominal (Cofinite)
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution
  weakeningSubstitution instantiateSubstitution substitute substituteByWeakening)
variable {S : Signature} {N : List (Ty S.arity)}

structure Model (S : Signature) (N : List (Ty S.arity)) extends ScopedModel.{0} S N where
  resources : ResourceModel
  predicate : (p : PredicateSymbol S) ->
    ((i : Fin p.arity) -> (types.interp (p.domain i)).Carrier) -> resources.pcm.Pred
  predicateStable : forall p args, resources.Stable (predicate p args)

abbrev extendEnvironment {G} (M : Model S N) (s : Ty S.arity)
    (value : (M.types.interp s).Carrier) (env : Environment M.toModel G) : Environment M.toModel (s :: G) :=
  (value,env)

def interp (M : Model S N) {context : List (Ty S.arity)} :
    Formula S N context -> Environment M.toModel context -> M.resources.pcm.Pred
  | .atom p args, env => M.predicate p (fun i => (eval M.toModel) (args i) env)
  | .equal t u, env => fun r => M.resources.discard r /\ (eval M.toModel) t env = (eval M.toModel) u env
  | .fresh s allowed n t, env => fun r => M.resources.discard r /\ Exists fun a =>
      (eval M.toModel) n env = (M.domain s allowed).atom a /\
        Lucifer.Nominal.Sets.Fresh (M.types.interp _) a ((eval M.toModel) t env)
  | .tensor a b, env => M.resources.pcm.star (interp M a env) (interp M b env)
  | .lolli a b, env => M.resources.pcm.wand (interp M a env) (interp M b env)
  | .conj a b, env => fun r => And (interp M a env r) (interp M b env r)
  | .plus a b, env => fun r => Or (interp M a env r) (interp M b env r)
  | .one, _ => M.resources.discard
  | .top, _ => fun _ => True
  | .zero, _ => fun _ => False
  | .bang a, env => M.resources.bang (interp M a env)
  | .all s body, env => fun r => forall v, interp M body (extendEnvironment M s v env) r
  | .ex s body, env => fun r => exists v, interp M body (extendEnvironment M s v env) r

  | .nabla s allowed body, env => fun r =>
      Cofinite (fun a => interp M body (extendEnvironment M s ((M.domain s allowed).atom a) env) r)

theorem interpStable (M : Model S N) {context : List (Ty S.arity)} :
    forall (f : Formula S N context) (env : Environment M.toModel context),
      M.resources.Stable (interp M f env) := by
  intro f
  induction f with
  | atom p args =>
    intro env
    exact M.predicateStable p (fun i => (eval M.toModel) (args i) env)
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
    exact ih (extendEnvironment M s v env) j d (h v)
  | ex s body ih =>
    intro env x y r j d h
    cases h with | intro v hv =>
    exact Exists.intro v (ih (extendEnvironment M s v env) j d hv)

  | nabla s allowed body ih =>
    intro env x y r j d h
    let .intro E he := h
    exact .intro E (fun a ha => ih _ j d (he a ha))

theorem interpSubstitution (M : Model S N) {source target : List (Ty S.arity)}
    (sigma : Substitution S source target) (env : Environment M.toModel target) :
    forall (f : Formula S N source),
      interp M (substituteFormula sigma f) env =
        interp M f (substituteEnvironment M.toModel sigma env) := by
  intro f
  induction f generalizing target env with
  | atom p args =>
    simp only [substituteFormula, interp]
    congr 1
    funext i
    exact evalSubst M.toModel (args i) sigma env
  | equal _ _ | fresh _ _ _ _ => simp only [substituteFormula, interp, evalSubst]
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
      have hh := ih (liftSubstitution s sigma) (extendEnvironment M s v env)
      rw [substitutionLift] at hh
      exact (congrArg (fun P => P r) hh).mp (h v)
    case mpr =>
      intro h v
      have hh := ih (liftSubstitution s sigma) (extendEnvironment M s v env)
      rw [substitutionLift] at hh
      exact (congrArg (fun P => P r) hh).mpr (h v)
  | ex s body ih =>
    funext r
    apply propext
    constructor
    case mp =>
      intro h
      cases h with
      | intro v hv =>
        have hh := ih (liftSubstitution s sigma) (extendEnvironment M s v env)
        rw [substitutionLift] at hh
        exact Exists.intro v ((congrArg (fun P => P r) hh).mp hv)
    case mpr =>
      intro h
      cases h with
      | intro v hv =>
        have hh := ih (liftSubstitution s sigma) (extendEnvironment M s v env)
        rw [substitutionLift] at hh
        exact Exists.intro v ((congrArg (fun P => P r) hh).mpr hv)

  | nabla s allowed body ih =>
    simp only [substituteFormula, interp, ih, substitutionLift]

def interpContext (M : Model S N) {context : List (Ty S.arity)} :
    Context S N context -> Environment M.toModel context -> M.resources.pcm.Pred
  | [], _ => M.resources.discard
  | A :: Gamma, env => M.resources.pcm.star (interp M A env) (interpContext M Gamma env)

def Valid {context : List (Ty S.arity)} (hist : History S N context) (Gamma : Context S N context) (C : Formula S N context) : Prop :=
  forall (M : Model S N) (env : Environment M.toModel context), History.Legal M.toScopedModel hist env ->
    forall (r : M.resources.pcm.Resource),
    interpContext M Gamma env r -> interp M C env r

theorem interpContextSubstitution (M : Model S N) {source target : List (Ty S.arity)}
    (sigma : Substitution S source target) (env : Environment M.toModel target) :
    forall (Gamma : Context S N source),
      interpContext M (Gamma.map (substituteFormula sigma)) env =
        interpContext M Gamma (substituteEnvironment M.toModel sigma env) := by
  intro Gamma
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    simp only [List.map_cons, interpContext]
    rw [interpSubstitution, ih]

theorem weakenContextInterp (M : Model S N) {context : List (Ty S.arity)} (Gamma : Context S N context)
    (env : Environment M.toModel context) (sort : (Ty S.arity)) (value : (M.types.interp sort).Carrier) :
    interpContext M (weakenContext sort Gamma) (extendEnvironment M sort value env) =
      interpContext M Gamma env := by
  have h := interpContextSubstitution M (weakeningSubstitution sort)
    (extendEnvironment M sort value env) Gamma
  have envEq : substituteEnvironment M.toModel (weakeningSubstitution sort)
      (extendEnvironment M sort value env) = env := by
    exact substitutionDrop M.toModel (value,env)
  rw [envEq] at h
  change interpContext M (Gamma.map (substituteFormula (weakeningSubstitution sort)))
    (extendEnvironment M sort value env) = interpContext M Gamma env
  exact h





theorem interpContextStable (M : Model S N) {context : List (Ty S.arity)} :
    forall (Gamma : Context S N context) (env : Environment M.toModel context),
      M.resources.Stable (interpContext M Gamma env) := by
  intro Gamma
  induction Gamma with
  | nil => intro env; exact M.resources.discardPersistent.stable
  | cons A Gamma ih =>
    intro env
    exact M.resources.stableStar (interpStable M A env)


theorem interpContextAppend (M : Model S N) {context : List (Ty S.arity)} (Gamma Delta : Context S N context)
    (env : Environment M.toModel context) :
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


theorem interpContextPerm (M : Model S N) {context : List (Ty S.arity)} {Gamma Delta : Context S N context}
    (env : Environment M.toModel context) (perm : Gamma.Perm Delta) :
    interpContext M Gamma env = interpContext M Delta env := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [interpContext, ih]
  | swap A B Gamma =>
    simp only [interpContext]
    rw [<- M.resources.pcm.star_assoc, M.resources.pcm.star_comm (interp M B env),
      M.resources.pcm.star_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2




theorem interpContextSingleton (M : Model S N) {context : List (Ty S.arity)}
    (A : Formula S N context) (env : Environment M.toModel context) :
    interpContext M [A] env = interp M A env := by
  change M.resources.pcm.star (interp M A env) M.resources.discard = interp M A env
  rw [M.resources.pcm.star_comm]
  exact M.resources.discardStar (interpStable M A env)





theorem instantiateEnvironment (M : Model S N) {context : List (Ty S.arity)} (sort : (Ty S.arity))
    (term : Term S context sort) (env : Environment M.toModel context) :
    substituteEnvironment M.toModel (instantiateSubstitution sort term) env =
      extendEnvironment M sort ((eval M.toModel) term env) env := by
  apply environmentExt M.toModel
  intro A v
  unfold substituteEnvironment
  rw [lookupPack]
  cases v <;> rfl

theorem interpInstantiate (M : Model S N) {context : List (Ty S.arity)} (sort : (Ty S.arity))
    (term : Term S context sort) (body : Formula S N (sort :: context))
    (env : Environment M.toModel context) :
    interp M (instantiate sort term body) env =
      interp M body (extendEnvironment M sort ((eval M.toModel) term env) env) := by
  unfold instantiate
  rw [interpSubstitution, instantiateEnvironment]





theorem weakenFormulaInterp (M : Model S N) {context : List (Ty S.arity)} (A : Formula S N context)
    (env : Environment M.toModel context) (sort : (Ty S.arity)) (value : (M.types.interp sort).Carrier) :
    interp M (weakenFormula sort A) (extendEnvironment M sort value env) = interp M A env := by
  have h := interpSubstitution M (weakeningSubstitution sort)
    (extendEnvironment M sort value env) A
  have envEq : substituteEnvironment M.toModel (weakeningSubstitution sort)
      (extendEnvironment M sort value env) = env := by
    exact substitutionDrop M.toModel (value,env)
  rw [envEq] at h
  change interp M (substituteFormula (weakeningSubstitution sort) A)
    (extendEnvironment M sort value env) = interp M A env
  exact h

theorem interpContextPersistent (M : Model S N) {context : List (Ty S.arity)}
    (Gamma : Context S N context) (env : Environment M.toModel context)
    (reusable : Reusable Gamma) : M.resources.Persistent (interpContext M Gamma env) := by
  induction Gamma with
  | nil => exact M.resources.discardPersistent
  | cons A Gamma ih =>
    have hA := reusable A (List.Mem.head Gamma)
    cases hA with
    | intro B hAB =>
      subst A
      exact M.resources.persistentStar (M.resources.bangPersistent _) (ih (fun X h => reusable X (List.Mem.tail _ h)))

end Lucifer.HigherOrder.Nominal.Scoped
