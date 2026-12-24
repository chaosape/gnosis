import Lucifer.HigherOrder.Nominal.Inductive.Positive.Strict
import Lucifer.HigherOrder.Nominal.Inductive.Positive.SemanticLaws
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.SemanticLaws

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Strict
open Lucifer.Nominal.Sets
open Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)}

mutual
  theorem embedInterp (M : Scoped.SupportedModel S N) {G} (a : Mutual.Formula S N G)
      (env : Environment M.toModel G) : interp M (embed a) env = Mutual.interp M a env := by
    match a with
    | .atom _ _ | .equal _ _ | .fresh _ _ _ _ | .one | .top | .zero => rfl
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [embed, interp, Mutual.interp, embedInterp M a env, embedInterp M b env]
    | .bang a => simp only [embed, interp, Mutual.interp, embedInterp M a env]
    | .all s a | .ex s a | .nabla s allowed a => simp only [embed, interp, Mutual.interp, embedInterp M a]
    | .mu b i args =>
      have operators : familyOperator M (fun j => embedBody (b j)) = Mutual.familyOperator M b := by
        apply Map.ext
        funext rho J j
        apply Map.ext
        funext e
        apply ResourceAction.Assertion.ext
        rw [familyOperatorAgreement, Mutual.familyOperatorAgreement]
        exact embedBodyEvaluation M (b j) rho e
      change ((Kernel.Predicate.Family.least M (familyOperator M (fun j => embedBody (b j))) i).toFun
        (substituteEnvironment M.toModel args env)).predicate.toFun = _
      rw [operators]
      rfl
  theorem embedBodyEvaluation (M : Scoped.SupportedModel S N) {P G} (b : Mutual.Body S N P G)
      (rho : ResourceValuation M P) (env : Environment M.toModel G) :
      Pattern.evaluate M (fun j env => ((rho j).toFun env).predicate.toFun) (embedBody b) env =
      Mutual.Body.evaluate M (fun j env => ((rho j).toFun env).predicate.toFun) b env := by
    match b with
    | .recur _ _ => rfl
    | .fixed a => exact embedInterp M a env
    | .tensor a b | .conj a b | .plus a b =>
      simp only [embedBody, Pattern.evaluate, Mutual.Body.evaluate, embedBodyEvaluation M a rho env, embedBodyEvaluation M b rho env]
    | .lolli a b | .bang b =>
      simp only [embedBody, Pattern.evaluate, Mutual.Body.evaluate, embedInterp, embedBodyEvaluation M b rho env]
    | .all s a | .ex s a | .nabla s allowed a =>
      simp only [embedBody, Pattern.evaluate, Mutual.Body.evaluate, embedBodyEvaluation M a rho]
end

theorem embedFamilyOperator (M : Scoped.SupportedModel S N) {P} (b : Mutual.Family S N P) :
    familyOperator M (fun j => embedBody (b j)) = Mutual.familyOperator M b := by
  apply Map.ext
  funext rho K i
  apply Map.ext
  funext env
  apply ResourceAction.Assertion.ext
  rw [familyOperatorAgreement, Mutual.familyOperatorAgreement]
  exact embedBodyEvaluation M (b i) rho env

theorem embedFamilyLeast (M : Scoped.SupportedModel S N) {P} (b : Mutual.Family S N P) :
    @Eq (ResourceValuation M P) (familyLeast M (fun j => embedBody (b j))) (Mutual.familyLeast M b) := by
  unfold familyLeast Mutual.familyLeast
  rw [embedFamilyOperator]

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Strict
