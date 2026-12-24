import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Single
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.SemanticLaws
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.SemanticLaws

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template
open Lucifer.Nominal.Sets
open Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)}

private def singleton {A : Type} {a : A} {X : A -> Type} (x : X a) : {b : A} -> Slot [a] b -> X b :=
  fun i => match i with | .here => x | .there j => nomatch j

/-- A singleton family has the same least fixed point as the corresponding
    relation operator. Both inclusions use semantic induction, not syntax. -/
theorem singletonLeast (M : Scoped.SupportedModel S N) {K} (b : Family S N [K])
    (f : Map (predicateSpace M K) (predicateSpace M K))
    (mono : M.action.RelationMonotone (M.toModel.envSpace K) f)
    (agrees : forall (v : ResourceValuation M [K]) env,
      Body.evaluate M (fun j env => ((v j).toFun env).predicate.toFun) (b .here) env =
      ((f.toFun (v .here)).toFun env).predicate.toFun) :
    familyLeast M b .here = M.action.relationLeast (M.toModel.envSpace K) f := by
  apply M.action.relationBelowAntisymm
  . let inv : ResourceValuation M [K] := singleton (X := fun J => (predicateSpace M J).Carrier) (M.action.relationLeast (M.toModel.envSpace K) f)
    have h : Kernel.Predicate.Family.Below M (familyLeast M b) inv := by
      apply familyLeastInduction
      intro J j env r hr
      cases j with
      | here =>
        rw [agrees] at hr
        exact M.action.relationLeastFold _ f mono env r hr
      | there j => nomatch j
    exact h .here
  . apply M.action.relationLeastInduction
    intro env r hr
    rw [<- agrees (familyLeast M b), <- familyOperatorAgreement] at hr
    have h := congrArg (fun v : ResourceValuation M [K] => v .here) (familyLeastFixed M b)
    rw [h] at hr
    exact hr

mutual
  theorem embedInterp (M : Scoped.SupportedModel S N) {G} (a : Kernel.Formula S N G)
      (env : Environment M.toModel G) : interp M (Single.embed a) env = Kernel.interp M a env := by
    match a with
    | .atom _ _ | .equal _ _ | .fresh _ _ _ _ | .one | .top | .zero => rfl
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [Single.embed, interp, Kernel.interp, embedInterp M a env, embedInterp M b env]
    | .bang a => simp only [Single.embed, interp, Kernel.interp, embedInterp M a env]
    | .all s a | .ex s a | .nabla s allowed a => simp only [Single.embed, interp, Kernel.interp, embedInterp M a]
    | .mu b args =>
      have h := singletonLeast M (Single.singleFamily (Single.embedBody b)) (Kernel.Body.operator M b)
        (Kernel.Body.operatorMonotone M b) (by
          intro v e
          change Body.evaluate M (fun j env => ((v j).toFun env).predicate.toFun) (Single.embedBody b) e = _
          rw [embedBodyEvaluation, Kernel.Body.operatorAgreement])
      change ((familyLeast M (Single.singleFamily (Single.embedBody b)) .here).toFun
        (substituteEnvironment M.toModel args env)).predicate.toFun = _
      rw [h]
      rfl
  theorem embedBodyEvaluation (M : Scoped.SupportedModel S N) {K G} (b : Kernel.Body S N K G)
      (v : ResourceValuation M [K]) (env : Environment M.toModel G) :
      Body.evaluate M (fun j env => ((v j).toFun env).predicate.toFun) (Single.embedBody b) env =
      Kernel.Body.evaluate M (fun env => ((v .here).toFun env).predicate.toFun) b env := by
    match b with
    | .recur args => rfl
    | .fixed a => exact embedInterp M a env
    | .tensor a b | .conj a b | .plus a b =>
      simp only [Single.embedBody, Body.evaluate, Kernel.Body.evaluate, embedBodyEvaluation M a v env, embedBodyEvaluation M b v env]
    | .lolli a b | .bang b =>
      simp only [Single.embedBody, Body.evaluate, Kernel.Body.evaluate, embedInterp, embedBodyEvaluation M b v env]
    | .all s a | .ex s a | .nabla s allowed a =>
      simp only [Single.embedBody, Body.evaluate, Kernel.Body.evaluate, embedBodyEvaluation M a v]
end

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template
