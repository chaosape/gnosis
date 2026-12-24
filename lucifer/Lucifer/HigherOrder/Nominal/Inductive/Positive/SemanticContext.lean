import Lucifer.HigherOrder.Nominal.Inductive.Positive.SemanticLaws

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Lucifer.HigherOrder.Quantified (weakeningSubstitution instantiateSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

def interpContext (M : Scoped.SupportedModel S N) {context : List (Ty S.arity)} :
    Context S N context -> Environment M.toModel context -> M.resources.pcm.Pred
  | [], _ => M.resources.discard
  | A :: Gamma, env => M.resources.pcm.star (interp M A env) (interpContext M Gamma env)

theorem interpContextSubstitution (M : Scoped.SupportedModel S N) {source target : List (Ty S.arity)}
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

theorem weakenContextInterp (M : Scoped.SupportedModel S N) {context : List (Ty S.arity)} (Gamma : Context S N context)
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





theorem interpContextStable (M : Scoped.SupportedModel S N) {context : List (Ty S.arity)} :
    forall (Gamma : Context S N context) (env : Environment M.toModel context),
      M.resources.Stable (interpContext M Gamma env) := by
  intro Gamma
  induction Gamma with
  | nil => intro env; exact M.resources.discardPersistent.stable
  | cons A Gamma ih =>
    intro env
    exact M.resources.stableStar (interpStable M A env)


theorem interpContextAppend (M : Scoped.SupportedModel S N) {context : List (Ty S.arity)} (Gamma Delta : Context S N context)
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


theorem interpContextPerm (M : Scoped.SupportedModel S N) {context : List (Ty S.arity)} {Gamma Delta : Context S N context}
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




theorem interpContextSingleton (M : Scoped.SupportedModel S N) {context : List (Ty S.arity)}
    (A : Formula S N context) (env : Environment M.toModel context) :
    interpContext M [A] env = interp M A env := by
  change M.resources.pcm.star (interp M A env) M.resources.discard = interp M A env
  rw [M.resources.pcm.star_comm]
  exact M.resources.discardStar (interpStable M A env)





theorem instantiateEnvironment (M : Scoped.SupportedModel S N) {context : List (Ty S.arity)} (sort : (Ty S.arity))
    (term : Term S context sort) (env : Environment M.toModel context) :
    substituteEnvironment M.toModel (instantiateSubstitution sort term) env =
      extendEnvironment M sort ((eval M.toModel) term env) env := by
  apply environmentExt M.toModel
  intro A v
  unfold substituteEnvironment
  rw [lookupPack]
  cases v <;> rfl

theorem interpInstantiate (M : Scoped.SupportedModel S N) {context : List (Ty S.arity)} (sort : (Ty S.arity))
    (term : Term S context sort) (body : Formula S N (sort :: context))
    (env : Environment M.toModel context) :
    interp M (instantiate sort term body) env =
      interp M body (extendEnvironment M sort ((eval M.toModel) term env) env) := by
  unfold instantiate
  rw [interpSubstitution, instantiateEnvironment]





theorem weakenFormulaInterp (M : Scoped.SupportedModel S N) {context : List (Ty S.arity)} (A : Formula S N context)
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

theorem interpContextPersistent (M : Scoped.SupportedModel S N) {context : List (Ty S.arity)}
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


end Lucifer.HigherOrder.Nominal.Inductive.Positive
