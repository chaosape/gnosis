import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Context
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.ReplacementLaws
import Lucifer.HigherOrder.Nominal.Inductive.Positive.SemanticContext
import Lucifer.HigherOrder.Nominal.Equational.Soundness

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Inductive.Kernel.Predicate (Valuation)
open Inductive (predicateSpace)
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

abbrev interp (M : Scoped.SupportedModel S N) {P G} (rho : Valuation M P)
    (a : Formula S N P G) (env : Environment M.toModel G) : M.resources.pcm.Pred := a.interp M rho env

def interpContext (M : Scoped.SupportedModel S N) {P G} (rho : Valuation M P) :
    Context S N P G -> Environment M.toModel G -> M.resources.pcm.Pred
  | [], _ => M.resources.discard
  | a :: g, env => M.resources.pcm.star (interp M rho a env) (interpContext M rho g env)

theorem interpStable (M : Scoped.SupportedModel S N) {P G} (rho : Valuation M P)
    (a : Formula S N P G) (env : Environment M.toModel G) : M.resources.Stable (interp M rho a env) := by
  change M.resources.Stable (a.interp M rho env)
  rw [<- Formula.agreement]
  exact ((a.meaning M).toFun (rho,env)).stable

theorem interpContextStable (M : Scoped.SupportedModel S N) {P} (rho : Valuation M P) {context : List (Ty S.arity)} :
    forall (Gamma : Context S N P context) (env : Environment M.toModel context),
      M.resources.Stable (interpContext M rho Gamma env) := by
  intro Gamma
  induction Gamma with
  | nil => intro env; exact M.resources.discardPersistent.stable
  | cons A Gamma ih =>
    intro env
    exact M.resources.stableStar (interpStable M rho A env)

theorem interpContextAppend (M : Scoped.SupportedModel S N) {P} (rho : Valuation M P) {context : List (Ty S.arity)} (Gamma Delta : Context S N P context)
    (env : Environment M.toModel context) :
    interpContext M rho (Gamma ++ Delta) env =
      M.resources.pcm.star (interpContext M rho Gamma env) (interpContext M rho Delta env) := by
  induction Gamma with
  | nil =>
    simp only [List.nil_append, interpContext]
    exact (M.resources.discardStar (interpContextStable M rho Delta env)).symm
  | cons A Gamma ih =>
    simp only [List.cons_append, interpContext]
    rw [ih]
    exact (M.resources.pcm.star_assoc _ _ _).symm

theorem interpContextPerm (M : Scoped.SupportedModel S N) {P} (rho : Valuation M P) {context : List (Ty S.arity)} {Gamma Delta : Context S N P context}
    (env : Environment M.toModel context) (perm : Gamma.Perm Delta) :
    interpContext M rho Gamma env = interpContext M rho Delta env := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [interpContext, ih]
  | swap A B Gamma =>
    simp only [interpContext]
    rw [<- M.resources.pcm.star_assoc, M.resources.pcm.star_comm (interp M rho B env),
      M.resources.pcm.star_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem interpContextSingleton (M : Scoped.SupportedModel S N) {P} (rho : Valuation M P) {context : List (Ty S.arity)}
    (A : Formula S N P context) (env : Environment M.toModel context) :
    interpContext M rho [A] env = interp M rho A env := by
  change M.resources.pcm.star (interp M rho A env) M.resources.discard = interp M rho A env
  rw [M.resources.pcm.star_comm]
  exact M.resources.discardStar (interpStable M rho A env)

theorem factMeaning {P G} (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (f : Equational.Fact S N G) (r) :
    interp M rho (.fact f) env r <-> M.resources.discard r /\ f.Holds M.toScopedModel env := by
  cases f <;> rfl

theorem factPersistent {P G} (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (f : Equational.Fact S N G) :
    M.resources.Persistent (interp M rho (.fact f) env) where
  stable := interpStable M rho (.fact f) env
  drop := fun proof => ((factMeaning M rho env f _).mp proof).1
  copy := by
    intro r proof
    have value := (factMeaning M rho env f r).mp proof
    exact M.resources.pcm.starIntro ((M.resources.pcm.leftId r r).mpr rfl)
      ((factMeaning M rho env f _).mpr (.intro M.resources.empty value.2)) proof

theorem interpContextPersistent (M : Scoped.SupportedModel S N) {P} (rho : Valuation M P) {context : List (Ty S.arity)}
    (Gamma : Context S N P context) (env : Environment M.toModel context)
    (reusable : Reusable Gamma) : M.resources.Persistent (interpContext M rho Gamma env) := by
  induction Gamma with
  | nil => exact M.resources.discardPersistent
  | cons A Gamma ih =>
    have hA := reusable A (List.Mem.head Gamma)
    cases hA with
    | inl boxed =>
      let .intro B hAB := boxed
      subst A
      exact M.resources.persistentStar (M.resources.bangPersistent _) (ih (fun X h => reusable X (List.Mem.tail _ h)))
    | inr pure =>
      let .intro f hf := pure
      subst A
      exact M.resources.persistentStar (factPersistent M rho env f) (ih (fun X h => reusable X (List.Mem.tail _ h)))

theorem termWeakenMeaning (M : Scoped.SupportedModel S N) {P G s} (rho : Valuation M P)
    (a : Formula S N P G) (env : Environment M.toModel G) (value : (M.types.interp s).Carrier) :
    interp M rho (a.substitute (weakeningSubstitution s)) (value,env) = interp M rho a env := by
  rw [interp, Formula.interpSubstitution, substitutionDrop]

theorem termWeakenContext (M : Scoped.SupportedModel S N) {P G s} (rho : Valuation M P)
    (g : Context S N P G) (env : Environment M.toModel G) (value : (M.types.interp s).Carrier) :
    interpContext M rho (weakenTerm s g) (value,env) = interpContext M rho g env := by
  induction g with
  | nil => rfl
  | cons a g ih => simp only [weakenTerm, List.map_cons, interpContext, termWeakenMeaning] at *; rw [ih]

theorem termInstantiateMeaning (M : Scoped.SupportedModel S N) {P G s} (rho : Valuation M P)
    (a : Formula S N P (s :: G)) (env : Environment M.toModel G) (t : Term S G s) :
    interp M rho (a.instantiateTerm t) env = interp M rho a (eval M.toModel t env,env) := by
  rw [interp, Formula.instantiateTerm, Formula.interpSubstitution]
  rw [Inductive.Positive.instantiateEnvironment]

theorem predicateWeakenMeaning (M : Scoped.SupportedModel S N) {P G K} (rho : Valuation M P)
    (a : Formula S N P G) (env : Environment M.toModel G) (value : (predicateSpace M K).Carrier) :
    interp M (cons value rho) (a.rename (fun i => .there i)) env = interp M rho a env := by
  exact a.interpRename M (fun i => .there i) _ env

theorem predicateWeakenContext (M : Scoped.SupportedModel S N) {P G K} (rho : Valuation M P)
    (g : Context S N P G) (env : Environment M.toModel G) (value : (predicateSpace M K).Carrier) :
    interpContext M (cons value rho) (weakenPredicate K g) env = interpContext M rho g env := by
  induction g with
  | nil => rfl
  | cons a g ih => simp only [weakenPredicate, List.map_cons, interpContext, predicateWeakenMeaning] at *; rw [ih]

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
