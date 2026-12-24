import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Family
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Semantics
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.System

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
open Inductive.Kernel.Predicate (Slot Valuation)
open Inductive.Mutual.Nested
open Lucifer.Nominal.Sets
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P : List (List (Ty S.arity))} {G K : List (Ty S.arity)}

theorem bodiesMeaning (M : Scoped.SupportedModel S N) (e : Equations S N R)
    (rho : Valuation M P) (env : Environment M.toModel G) (v : Valuation M R)
    (i : Slot R K) (args : Environment M.toModel K) :
    (bodies e i).interp M (Slots.join v rho) (joinEnvironment M K G args env) = (e i).interp M v args := by
  rw [bodies, Family.Deep.raise, Formula.interpSubstitution, formalEnvironment, Formula.interpRename]
  have labels : @Eq (Valuation M R) (fun i => Slots.join v rho (Slots.left P i)) v := by
    funext J j
    exact Slots.joinLeft v rho j
  rw [labels, templateMeaning]

/-- The compiled simultaneous solution agrees with the original source
    system, including positive trees rejected by the old strict compiler. -/
theorem resultMeaning (M : Scoped.SupportedModel S N) (e : Equations S N R) (positive : check e = true)
    (rho : Valuation M P) (env : Environment M.toModel G) :
    @Eq (Valuation M R) (Family.semanticLeast M rho env (bodies e)) ((system e positive).meaning M) := by
  have oldClosed : Family.Prefixed M rho env (bodies e) ((system e positive).meaning M) := by
    intro J j args r member
    rw [bodiesMeaning] at member
    exact (system e positive).fold M j args r member
  have newClosed : Family.Prefixed M rho env (bodies e) (Family.semanticLeast M rho env (bodies e)) :=
    Family.Positive.semanticLeastPrefixed (bodiesPositive e positive) (Family.Deep.parameterScope P G) M rho env
      (Family.Deep.parameterScopeLegal M rho env)
  have oldBelow : Inductive.Kernel.Predicate.Family.Below M ((system e positive).meaning M)
      (Family.semanticLeast M rho env (bodies e)) :=
    (system e positive).induction M _ (by
      intro J j args r member
      apply newClosed j args r
      rw [bodiesMeaning]
      exact member)
  funext J j
  apply Map.ext
  funext args
  apply ResourceAction.Assertion.ext M.action
  funext r
  apply propext
  exact .intro (fun member => Family.semanticLeastBelowPrefixed M rho env (bodies e) _ oldClosed j args member)
    (oldBelow j args r)

theorem callMeaning (M : Scoped.SupportedModel S N) (e : Equations S N R) (positive : check e = true)
    (rho : Valuation M P) (env : Environment M.toModel G) (i : Slot R K) (args : Substitution S K G) :
    (call e i args).interp M rho env =
      (((system e positive).meaning M i).toFun (substituteEnvironment M.toModel args env)).predicate.toFun := by
  rw [<- resultOpen e i args, Formula.openArgumentsMeaning]
  change ((Family.semanticLeast M rho env (bodies e) i).toFun (substituteEnvironment M.toModel args env)).predicate.toFun = _
  exact congrArg (fun v : Valuation M R => ((v i).toFun (substituteEnvironment M.toModel args env)).predicate.toFun)
    (resultMeaning M e positive rho env)

theorem compileMeaning (M : Scoped.SupportedModel S N) (e : Equations S N R)
    (a : Replacement S N R P G) (compiled : compile e = some (@a))
    (rho : Valuation M P) (env : Environment M.toModel G) :
    @Eq (Valuation M R) (fun i => ((a i).abstract M).toFun (rho,env))
      ((system e ((compileSome e a).mp compiled).1).meaning M) := by
  have eq := ((compileSome e a).mp compiled).2
  have meanings := congrArg (fun v : Replacement S N R P G => fun {K} (i : Slot R K) => ((v i).abstract M).toFun (rho,env)) eq
  exact meanings.symm.trans (resultMeaning M e _ rho env)

theorem systemReconstruct (f : Inductive.Kernel.Predicate.Family.System S N R) : system f.body (systemAccepted f) = f := by
  cases f
  rfl

theorem systemMeaning (M : Scoped.SupportedModel S N) (f : Inductive.Kernel.Predicate.Family.System S N R)
    (rho : Valuation M P) (env : Environment M.toModel G) :
    @Eq (Valuation M R) (Family.semanticLeast M rho env (bodies f.body)) (f.meaning M) := by
  have eq := resultMeaning M f.body (systemAccepted f) rho env
  rw [systemReconstruct] at eq
  exact eq

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
