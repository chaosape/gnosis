import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Syntax
import Lucifer.HigherOrder.Nominal.PredicateWorld.Signature
import Lucifer.HigherOrder.Nominal.Inductive.Positive.SemanticLaws

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
open Lucifer.Nominal.Sets
open Inductive (predicateSpace argumentEnvironment)
open Inductive.Kernel.Predicate (Slot Valuation valuationSpace)
variable {S : Signature} {N : List (Ty S.arity)}

def extendTerm (M : Scoped.SupportedModel S N) {P G} (s : Ty S.arity) :
    Map ((environmentSpace M P G).product (M.types.interp s)) (environmentSpace M P (s :: G)) where
  toFun := fun x => (x.1.1,(x.2,x.1.2))
  finite := .intro [] (functionSupport.mpr (fun _ _ _ => rfl))

def Formula.meaning (M : Scoped.SupportedModel S N) {P G} : Formula S N P G ->
    Map (environmentSpace M P G) M.action.assertions
  | .fixed a => (a.meaning M).compose (Map.second _ _)
  | .pred i args => (Map.application _ _).compose
      (((Slot.project (predicateSpace M) i).compose (Map.first _ _)).pair
        ((argumentEnvironment M args).compose (Map.second _ _)))
  | .tensor a b => M.action.tensor.compose ((a.meaning M).pair (b.meaning M))
  | .lolli a b => M.action.lolli.compose ((a.meaning M).pair (b.meaning M))
  | .conj a b => M.action.conj.compose ((a.meaning M).pair (b.meaning M))
  | .plus a b => M.action.plus.compose ((a.meaning M).pair (b.meaning M))
  | .bang a => M.action.bang.compose (a.meaning M)
  | .all s a => (M.action.universal (M.types.interp s)).compose (Map.curry ((a.meaning M).compose (extendTerm M s)))
  | .ex s a => (M.action.existential (M.types.interp s)).compose (Map.curry ((a.meaning M).compose (extendTerm M s)))
  | .nabla s allowed a => M.action.generic.compose (Map.curry ((a.meaning M).compose
      ((extendTerm M s).compose ((Map.first _ _).pair ((M.domain s allowed).asMap.compose (Map.second _ _))))))
  | .allPred K a => allPredicate M K (a.meaning M)
  | .exPred K a => existsPredicate M K (a.meaning M)

theorem extendTermSupported (M : Scoped.SupportedModel S N) {P G E} (s : Ty S.arity) :
    SupportedBy E (extendTerm (P := P) (G := G) M s) := SupportedBy.ofEquiv (fun _ _ _ => rfl)

theorem extendPredicateSupported (M : Scoped.SupportedModel S N) {P G E} (K : List (Ty S.arity)) :
    SupportedBy E (extendPredicate (P := P) (G := G) M K) := SupportedBy.ofEquiv (by
  intro p _ x
  apply Prod.ext
  . funext J i
    cases i <;> rfl
  . rfl)

theorem Formula.supported (M : Scoped.SupportedModel S N) (symbols : PredicateParameters M) {P G}
    (a : Formula S N P G) : SupportedBy M.parameters (a.meaning M) := by
  induction a with
  | fixed a => exact (formulaSupported M symbols a).compose SupportedBy.second
  | pred i args =>
    exact SupportedBy.application.compose
      (((SupportedBy.project _ i).compose SupportedBy.first).pair ((SupportedBy.arguments M args).compose SupportedBy.second))
  | tensor a b ih jh => exact (SupportedBy.tensor M.action).compose (ih.pair jh)
  | lolli a b ih jh => exact (SupportedBy.lolli M.action).compose (ih.pair jh)
  | conj a b ih jh => exact (SupportedBy.conj M.action).compose (ih.pair jh)
  | plus a b ih jh => exact (SupportedBy.plus M.action).compose (ih.pair jh)
  | bang a ih => exact (SupportedBy.bang M.action).compose ih
  | all s a ih => exact (SupportedBy.all M.action _).compose ((ih.compose (extendTermSupported M s)).curry)
  | ex s a ih => exact (SupportedBy.ex M.action _).compose ((ih.compose (extendTermSupported M s)).curry)
  | nabla s allowed a ih =>
    exact (SupportedBy.nabla M.action).compose
      ((ih.compose ((extendTermSupported M s).compose (SupportedBy.first.pair ((SupportedBy.name _).compose SupportedBy.second)))).curry)
  | allPred K a ih => exact (SupportedBy.all M.action _).compose ((ih.compose (extendPredicateSupported M K)).curry)
  | exPred K a ih => exact (SupportedBy.ex M.action _).compose ((ih.compose (extendPredicateSupported M K)).curry)

def Formula.interp (M : Scoped.SupportedModel S N) {P G} (rho : Valuation M P) :
    Formula S N P G -> Environment M.toModel G -> M.resources.pcm.Pred
  | .fixed a, env => Inductive.Positive.interp M a env
  | .pred i args, env => ((rho i).toFun (substituteEnvironment M.toModel args env)).predicate.toFun
  | .tensor a b, env => M.resources.pcm.star (a.interp M rho env) (b.interp M rho env)
  | .lolli a b, env => M.resources.pcm.wand (a.interp M rho env) (b.interp M rho env)
  | .conj a b, env => fun r => a.interp M rho env r /\ b.interp M rho env r
  | .plus a b, env => fun r => a.interp M rho env r \/ b.interp M rho env r
  | .bang a, env => M.resources.bang (a.interp M rho env)
  | .all _ a, env => fun r => forall v, a.interp M rho (v,env) r
  | .ex _ a, env => fun r => exists v, a.interp M rho (v,env) r
  | .nabla s allowed a, env => fun r => Lucifer.Nominal.Cofinite (fun n => a.interp M rho ((M.domain s allowed).atom n,env) r)
  | .allPred _ a, env => fun r => forall v, a.interp M (cons v rho) env r
  | .exPred _ a, env => fun r => exists v, a.interp M (cons v rho) env r

theorem Formula.agreement (M : Scoped.SupportedModel S N) {P G} (a : Formula S N P G)
    (rho : Valuation M P) (env : Environment M.toModel G) :
    ((a.meaning M).toFun (rho,env)).predicate.toFun = a.interp M rho env := by
  match a with
  | .fixed a => exact Inductive.Positive.agreement M a env
  | .pred i args =>
    change ((rho i).toFun ((argumentEnvironment M args).toFun env)).predicate.toFun = _
    rw [Inductive.argumentEnvironmentAgreement]
    rfl
  | .tensor a b =>
    change M.resources.pcm.star ((a.meaning M).toFun (rho,env)).predicate.toFun ((b.meaning M).toFun (rho,env)).predicate.toFun = _
    rw [a.agreement M rho env, b.agreement M rho env]
    rfl
  | .lolli a b =>
    change M.resources.pcm.wand ((a.meaning M).toFun (rho,env)).predicate.toFun ((b.meaning M).toFun (rho,env)).predicate.toFun = _
    rw [a.agreement M rho env, b.agreement M rho env]
    rfl
  | .conj a b =>
    change (fun r => ((a.meaning M).toFun (rho,env)).predicate.toFun r /\ ((b.meaning M).toFun (rho,env)).predicate.toFun r) = _
    rw [a.agreement M rho env, b.agreement M rho env]
    rfl
  | .plus a b =>
    change (fun r => ((a.meaning M).toFun (rho,env)).predicate.toFun r \/ ((b.meaning M).toFun (rho,env)).predicate.toFun r) = _
    rw [a.agreement M rho env, b.agreement M rho env]
    rfl
  | .bang a => exact congrArg M.resources.bang (a.agreement M rho env)
  | .all s a =>
    funext r
    change (forall v, ((a.meaning M).toFun (rho,(v,env))).predicate.toFun r) = _
    simp only [a.agreement, interp]
  | .ex s a =>
    funext r
    change (exists v, ((a.meaning M).toFun (rho,(v,env))).predicate.toFun r) = _
    simp only [a.agreement, interp]
  | .nabla s allowed a =>
    funext r
    change Lucifer.Nominal.Cofinite (fun n => ((a.meaning M).toFun (rho,((M.domain s allowed).atom n,env))).predicate.toFun r) = _
    simp only [a.agreement, interp]
  | .allPred K a =>
    funext r
    change (forall v, ((a.meaning M).toFun (cons v rho,env)).predicate.toFun r) = _
    simp only [a.agreement, interp]
  | .exPred K a =>
    funext r
    change (exists v, ((a.meaning M).toFun (cons v rho,env)).predicate.toFun r) = _
    simp only [a.agreement, interp]
termination_by structural a

theorem Formula.interpSubstitution (M : Scoped.SupportedModel S N) {P G H} (a : Formula S N P G)
    (sigma : Substitution S G H) (rho : Valuation M P) (env : Environment M.toModel H) :
    (a.substitute sigma).interp M rho env = a.interp M rho (substituteEnvironment M.toModel sigma env) := by
  match a with
  | .fixed a => exact Inductive.Positive.interpSubstitution M sigma env a
  | .pred i args => simp only [substitute, interp, substitutionCompose]
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [substitute, interp, Formula.interpSubstitution M a, Formula.interpSubstitution M b]
  | .bang a => simp only [substitute, interp, Formula.interpSubstitution M a]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substitute, interp, Formula.interpSubstitution M a, substitutionLift]
  | .allPred K a | .exPred K a => simp only [substitute, interp, Formula.interpSubstitution M a]
termination_by structural a

theorem Formula.interpRename (M : Scoped.SupportedModel S N) {P Q G} (a : Formula S N P G)
    (r : Renaming P Q) (rho : Valuation M Q) (env : Environment M.toModel G) :
    (a.rename r).interp M rho env = a.interp M (fun i => rho (r i)) env := by
  match a with
  | .fixed a | .pred i args => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b => simp only [rename, interp, Formula.interpRename M a, Formula.interpRename M b]
  | .bang a => simp only [rename, interp, Formula.interpRename M a]
  | .all s a | .ex s a | .nabla s allowed a => simp only [rename, interp, Formula.interpRename M a]
  | .allPred K a | .exPred K a =>
    have same (v : (predicateSpace M K).Carrier) :
        @Eq (Valuation M (K :: P)) (fun i => cons v rho (liftRenaming K r i)) (cons v (fun i => rho (r i))) := by
      funext J i
      cases i <;> rfl
    simp only [rename, interp, Formula.interpRename M a, same]
termination_by structural a

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
