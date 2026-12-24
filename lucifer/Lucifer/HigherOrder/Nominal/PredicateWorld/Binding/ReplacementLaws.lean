import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Closure
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.ReplacementIdentity

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
open Lucifer.Nominal.Sets
open Inductive (predicateSpace)
open Inductive.Kernel.Predicate (Slot Valuation)
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

theorem underEnvironment (M : Scoped.SupportedModel S N) {G H} (K : List (Ty S.arity)) (sigma : Substitution S G H)
    (args : Environment M.toModel K) (env : Environment M.toModel H) :
    substituteEnvironment M.toModel (underArguments K sigma) (joinEnvironment M K H args env) =
      joinEnvironment M K G args (substituteEnvironment M.toModel sigma env) := by
  induction K with
  | nil => rfl
  | cons s K ih =>
    simp only [underArguments, joinEnvironment, substitutionLift]
    exact Prod.ext rfl (ih args.2)

theorem lookupFormal (M : Scoped.SupportedModel S N) {K G s} (v : Var K s)
    (args : Environment M.toModel K) (env : Environment M.toModel G) :
    lookup M.toModel (formalVar v) (joinEnvironment M K G args env) = lookup M.toModel v args := by
  induction v with
  | here => rfl
  | there v ih => exact ih args.2

theorem formalEnvironment (M : Scoped.SupportedModel S N) (K G : List (Ty S.arity))
    (args : Environment M.toModel K) (env : Environment M.toModel G) :
    substituteEnvironment M.toModel (formalArguments K G) (joinEnvironment M K G args env) = args := by
  apply environmentExt M.toModel
  intro s v
  unfold substituteEnvironment
  rw [lookupPack]
  exact lookupFormal M v args env

theorem lookupCapture (M : Scoped.SupportedModel S N) {G s} (K : List (Ty S.arity)) (v : Var G s)
    (args : Environment M.toModel K) (env : Environment M.toModel G) :
    lookup M.toModel (captureVar K v) (joinEnvironment M K G args env) = lookup M.toModel v env := by
  induction K with
  | nil => rfl
  | cons s K ih => exact ih args.2

theorem captureEnvironment (M : Scoped.SupportedModel S N) (K G : List (Ty S.arity))
    (args : Environment M.toModel K) (env : Environment M.toModel G) :
    substituteEnvironment M.toModel (captureArguments K G) (joinEnvironment M K G args env) = env := by
  apply environmentExt M.toModel
  intro s v
  unfold substituteEnvironment
  rw [lookupPack]
  exact lookupCapture M K v args env

def Replacement.valuation (M : Scoped.SupportedModel S N) {P Q G} (r : Replacement S N P Q G)
    (rho : Valuation M Q) (env : Environment M.toModel G) : Valuation M P :=
  fun i => ((r i).abstract M).toFun (rho,env)

theorem Replacement.valuationMapTerms (M : Scoped.SupportedModel S N) {P Q G H} (r : Replacement S N P Q G)
    (sigma : Substitution S G H) (rho : Valuation M Q) (env : Environment M.toModel H) :
    @Eq (Valuation M P) (Replacement.valuation M (Replacement.mapTerms r sigma) rho env)
      (r.valuation M rho (substituteEnvironment M.toModel sigma env)) := by
  funext K i
  apply Map.ext
  funext args
  apply ResourceAction.Assertion.ext M.action
  change (((((r i).substitute (underArguments K sigma)).abstract M).toFun (rho,env)).toFun args).predicate.toFun = _
  rw [Formula.abstractMeaning, Formula.interpSubstitution, underEnvironment]
  exact (Formula.abstractMeaning M (r i) rho _ args).symm

theorem Replacement.valuationIdentity (M : Scoped.SupportedModel S N) {P G}
    (rho : Valuation M P) (env : Environment M.toModel G) :
    @Eq (Valuation M P) (Replacement.valuation M (Replacement.identity (S := S) (N := N) P G) rho env) rho := by
  funext K i
  apply Map.ext
  funext args
  apply ResourceAction.Assertion.ext M.action
  change (((((Formula.pred i (formalArguments K G) : Formula S N P (K ++ G)).abstract M).toFun (rho,env)).toFun args).predicate.toFun) = _
  rw [Formula.abstractMeaning, Formula.interp, formalEnvironment]

theorem Replacement.valuationLift (M : Scoped.SupportedModel S N) {P Q G} (K : List (Ty S.arity))
    (r : Replacement S N P Q G) (rho : Valuation M Q) (env : Environment M.toModel G) (v : (predicateSpace M K).Carrier) :
    @Eq (Valuation M (K :: P)) (Replacement.valuation M (Replacement.lift K r) (PredicateWorld.cons v rho) env) (PredicateWorld.cons v (r.valuation M rho env)) := by
  funext J i
  cases i with
  | here =>
    apply Map.ext
    funext args
    apply ResourceAction.Assertion.ext M.action
    change (((((Formula.pred .here (formalArguments K G) : Formula S N (K :: Q) (K ++ G)).abstract M).toFun (PredicateWorld.cons v rho,env)).toFun args).predicate.toFun) = _
    rw [Formula.abstractMeaning, Formula.interp, formalEnvironment]
    rfl
  | there i =>
    apply Map.ext
    funext args
    apply ResourceAction.Assertion.ext M.action
    change (((((r i).rename (fun i => .there i)).abstract M).toFun (PredicateWorld.cons v rho,env)).toFun args).predicate.toFun = _
    rw [Formula.abstractMeaning, Formula.interpRename]
    exact (Formula.abstractMeaning M (r i) rho env args).symm

theorem Formula.interpReplace (M : Scoped.SupportedModel S N) {P Q G} (a : Formula S N P G)
    (r : Replacement S N P Q G) (rho : Valuation M Q) (env : Environment M.toModel G) :
    (a.replace r).interp M rho env = a.interp M (r.valuation M rho env) env := by
  match a with
  | .fixed a => rfl
  | .pred i args => exact Formula.openArgumentsMeaning M (r i) args rho env
  | .tensor a b | .lolli a b | .conj a b | .plus a b => simp only [replace, interp, Formula.interpReplace M a, Formula.interpReplace M b]
  | .bang a => simp only [replace, interp, Formula.interpReplace M a]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [replace, interp, Formula.interpReplace M a, Replacement.valuationMapTerms,
      substitutionDrop]
  | .allPred K a | .exPred K a =>
    simp only [replace, interp, Formula.interpReplace M a, Replacement.valuationLift]
termination_by structural a

theorem Replacement.valuationSingle (M : Scoped.SupportedModel S N) {P K G} (a : Formula S N P (K ++ G))
    (rho : Valuation M P) (env : Environment M.toModel G) :
    @Eq (Valuation M (K :: P)) (Replacement.valuation M (Replacement.single a) rho env) (PredicateWorld.cons ((a.abstract M).toFun (rho,env)) rho) := by
  funext J i
  cases i with
  | here => rfl
  | there i => exact congrArg (fun v : Valuation M P => v i) (Replacement.valuationIdentity M rho env)

theorem Formula.interpInstantiatePredicate (M : Scoped.SupportedModel S N) {P K G} (a : Formula S N (K :: P) G)
    (value : Formula S N P (K ++ G)) (rho : Valuation M P) (env : Environment M.toModel G) :
    (a.instantiatePredicate value).interp M rho env = a.interp M (PredicateWorld.cons ((value.abstract M).toFun (rho,env)) rho) env := by
  rw [instantiatePredicate, Formula.interpReplace, Replacement.valuationSingle]

theorem Replacement.valuationCompose (M : Scoped.SupportedModel S N) {P Q R G H}
    (r : Replacement S N P Q G) (sigma : Substitution S G H) (q : Replacement S N Q R H)
    (rho : Valuation M R) (env : Environment M.toModel H) :
    @Eq (Valuation M P) (Replacement.valuation M (Replacement.compose r sigma q) rho env)
      (Replacement.valuation M r (Replacement.valuation M q rho env) (substituteEnvironment M.toModel sigma env)) := by
  funext K i
  apply Map.ext
  funext args
  apply ResourceAction.Assertion.ext M.action
  change ((((((r i).substitute (underArguments K sigma)).replace (q.mapTerms (captureArguments K H))).abstract M).toFun (rho,env)).toFun args).predicate.toFun = _
  rw [Formula.abstractMeaning, Formula.interpReplace, Replacement.valuationMapTerms, captureEnvironment,
    Formula.interpSubstitution, underEnvironment]
  exact (Formula.abstractMeaning M (r i) _ _ args).symm

theorem Replacement.valuationCons (M : Scoped.SupportedModel S N) {P Q G K}
    (a : Formula S N Q (K ++ G)) (r : Replacement S N P Q G) (rho : Valuation M Q) (env : Environment M.toModel G) :
    @Eq (Valuation M (K :: P)) (Replacement.valuation M (Replacement.cons a r) rho env)
      (PredicateWorld.cons ((a.abstract M).toFun (rho,env)) (r.valuation M rho env)) := by
  funext J i
  cases i <;> rfl

/-- A semantic instantiation theorem for the explicit binder syntax. This
    is not a constructor in the existing cut-free proof judgment. -/
theorem Formula.allPredEliminate (M : Scoped.SupportedModel S N) {P K G} (a : Formula S N (K :: P) G)
    (value : Formula S N P (K ++ G)) (rho : Valuation M P) (env : Environment M.toModel G)
    (r : M.resources.pcm.Resource) (h : (Formula.allPred K a).interp M rho env r) :
    (a.instantiatePredicate value).interp M rho env r := by
  rw [Formula.interpInstantiatePredicate]
  exact h ((value.abstract M).toFun (rho,env))

theorem Formula.exPredIntroduce (M : Scoped.SupportedModel S N) {P K G} (a : Formula S N (K :: P) G)
    (value : Formula S N P (K ++ G)) (rho : Valuation M P) (env : Environment M.toModel G)
    (r : M.resources.pcm.Resource) (h : (a.instantiatePredicate value).interp M rho env r) :
    (Formula.exPred K a).interp M rho env r := by
  rw [Formula.interpInstantiatePredicate] at h
  exact .intro ((value.abstract M).toFun (rho,env)) h

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
