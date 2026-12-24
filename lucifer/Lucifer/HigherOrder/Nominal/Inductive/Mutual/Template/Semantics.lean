import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template.SingleSemantics
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.Semantics
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.SemanticVariance

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template
open Lucifer.Nominal.Sets
open Kernel.Predicate (Slot)
open Nested (assignmentMeaning)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/- Agreement with the pre-existing supported template semantics, now at
   meanings of arbitrary new formulas. No proof-transport theorem is used. -/
mutual
  theorem instantiateInterp (M : Scoped.SupportedModel S N) {G}
      (a : Kernel.Predicate.Template S N P G) (rho : Assignment S N P) (env : Environment M.toModel G) :
      interp M (instantiate rho a) env = a.interp M (assignmentMeaning M rho) env := by
    match a with
    | .hole i args =>
      simp only [instantiate, interpSubstitution, Kernel.Predicate.Template.interp, assignmentMeaning, agreement]
    | .fixed a => exact embedInterp M a env
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [instantiate, interp, Kernel.Predicate.Template.interp, instantiateInterp M a rho env, instantiateInterp M b rho env]
    | .bang a => simp only [instantiate, interp, Kernel.Predicate.Template.interp, instantiateInterp M a rho env]
    | .all s a | .ex s a | .nabla s allowed a =>
      simp only [instantiate, interp, Kernel.Predicate.Template.interp, instantiateInterp M a rho]
    | .mu b args =>
      have h := singletonLeast M (Single.singleFamily (instantiateBody rho b))
        (Kernel.Predicate.Definition.operator M (assignmentMeaning M rho) b)
        (Kernel.Predicate.Definition.operatorMonotone M (assignmentMeaning M rho) b) (by
          intro v e
          change Body.evaluate M (fun j env => ((v j).toFun env).predicate.toFun) (instantiateBody rho b) e = _
          rw [instantiateBodyEvaluation, Kernel.Predicate.Definition.operatorAgreement])
      change ((familyLeast M (Single.singleFamily (instantiateBody rho b)) .here).toFun
        (substituteEnvironment M.toModel args env)).predicate.toFun = _
      rw [h]
      rfl
  theorem instantiateBodyEvaluation (M : Scoped.SupportedModel S N) {K G}
      (b : Kernel.Predicate.Definition S N P K G) (rho : Assignment S N P)
      (v : ResourceValuation M [K]) (env : Environment M.toModel G) :
      Body.evaluate M (fun j env => ((v j).toFun env).predicate.toFun) (instantiateBody rho b) env =
      Kernel.Predicate.Definition.evaluate M (assignmentMeaning M rho)
        (fun env => ((v .here).toFun env).predicate.toFun) b env := by
    match b with
    | .recur args => rfl
    | .fixed a => exact instantiateInterp M a rho env
    | .tensor a b | .conj a b | .plus a b =>
      simp only [instantiateBody, Body.evaluate, Kernel.Predicate.Definition.evaluate,
        instantiateBodyEvaluation M a rho v env, instantiateBodyEvaluation M b rho v env]
    | .lolli a b | .bang b =>
      simp only [instantiateBody, Body.evaluate, Kernel.Predicate.Definition.evaluate,
        instantiateInterp, instantiateBodyEvaluation M b rho v env]
    | .all s a | .ex s a | .nabla s allowed a =>
      simp only [instantiateBody, Body.evaluate, Kernel.Predicate.Definition.evaluate, instantiateBodyEvaluation M a rho v]
end

theorem semanticVariance (M : Scoped.SupportedModel S N) {G}
    (a : Kernel.Predicate.Template S N P G) (signs : Kernel.Predicate.Directions P)
    (checked : a.checkVariance signs true = true) {rho eta : Assignment S N P}
    (related : Kernel.Predicate.SemanticDirected M signs (assignmentMeaning M rho) (assignmentMeaning M eta)) :
    forall env r, interp M (instantiate rho a) env r -> interp M (instantiate eta a) env r := by
  intro env r h
  rw [instantiateInterp] at h
  rw [instantiateInterp]
  exact a.semanticVariance M signs checked related env r h

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template
