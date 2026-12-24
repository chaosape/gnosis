import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedBody
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Semantics

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedRoot
open Kernel.Predicate (Slot)
open Nested
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

theorem raiseEvaluation (M : Scoped.SupportedModel S N) {K G} (a : Body S N P G)
    (rho : ResourceValuation M P) (innerInv : ResourceValuation M [K]) (env : Environment M.toModel G) :
    Body.evaluate M (fun i env => ((Slots.join rho innerInv i).toFun env).predicate.toFun) (raise a) env =
      Body.evaluate M (fun i env => ((rho i).toFun env).predicate.toFun) a env := by
  rw [raise, Nested.evaluateBind]
  simp only [Body.evaluate, Slots.joinLeft, substitutionIdentity]

theorem lowerBodyEvaluation (M : Scoped.SupportedModel S N) {K G}
    (b : Kernel.Predicate.Definition S N P K G) (h : acceptedBody b = true)
    (rho : ResourceValuation M P) (innerInv : ResourceValuation M [K]) (env : Environment M.toModel G) :
    Body.evaluate M (fun i env => ((Slots.join rho innerInv i).toFun env).predicate.toFun) (lowerBody b h) env =
      Kernel.Predicate.Definition.evaluate M rho (fun env => ((innerInv .here).toFun env).predicate.toFun) b env := by
  match b with
  | .recur args => simp only [lowerBody, Body.evaluate, Kernel.Predicate.Definition.evaluate, Slots.joinRight]
  | .fixed a => exact (raiseEvaluation M (lower a h) rho innerInv env).trans (lowerEvaluation M a h rho env)
  | .tensor a b | .conj a b | .plus a b =>
    simp only [lowerBody, Body.evaluate, Kernel.Predicate.Definition.evaluate,
      lowerBodyEvaluation M a (Bool.and_eq_true_iff.mp h).1 rho innerInv env,
      lowerBodyEvaluation M b (Bool.and_eq_true_iff.mp h).2 rho innerInv env]
  | .lolli a b =>
    simp only [lowerBody, Body.evaluate, Kernel.Predicate.Definition.evaluate,
      closedFormulaInterp M a (Bool.and_eq_true_iff.mp h).1 rho env,
      lowerBodyEvaluation M b (Bool.and_eq_true_iff.mp h).2 rho innerInv env]
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a =>
    simp only [lowerBody, Body.evaluate, Kernel.Predicate.Definition.evaluate, lowerBodyEvaluation M a h rho innerInv]
termination_by structural b

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedRoot
