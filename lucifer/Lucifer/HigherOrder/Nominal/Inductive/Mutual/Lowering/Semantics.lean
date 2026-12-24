import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template.Semantics

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering
open Lucifer.Nominal.Sets
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/- Closed template meanings are independent of every supported valuation,
   not merely the valuations represented by object formulas. -/
mutual
  theorem closedMeaning (M : Scoped.SupportedModel S N) {G}
      (a : Kernel.Predicate.Template S N P G) (h : closed a = true)
      (rho eta : ResourceValuation M P) : a.meaning M rho = a.meaning M eta := by
    match a with
    | .hole _ _ => cases h
    | .fixed _ => rw [Kernel.Predicate.Template.meaning, Kernel.Predicate.Template.meaning]
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      rw [Kernel.Predicate.Template.meaning, Kernel.Predicate.Template.meaning,
        closedMeaning M a (Bool.and_eq_true_iff.mp h).1 rho eta, closedMeaning M b (Bool.and_eq_true_iff.mp h).2 rho eta]
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a =>
      rw [Kernel.Predicate.Template.meaning, Kernel.Predicate.Template.meaning, closedMeaning M a h rho eta]
    | .mu b args =>
      rw [Kernel.Predicate.Template.meaning, Kernel.Predicate.Template.meaning,
        Kernel.Predicate.Definition.operator, Kernel.Predicate.Definition.operator, bodyClosedMeaning M b h rho eta]
  theorem bodyClosedMeaning (M : Scoped.SupportedModel S N) {K G}
      (b : Kernel.Predicate.Definition S N P K G) (h : bodyClosed b = true)
      (rho eta : ResourceValuation M P) : b.meaning M rho = b.meaning M eta := by
    match b with
    | .recur _ => rw [Kernel.Predicate.Definition.meaning, Kernel.Predicate.Definition.meaning]
    | .fixed a => rw [Kernel.Predicate.Definition.meaning, Kernel.Predicate.Definition.meaning, closedMeaning M a h rho eta]
    | .tensor a b | .conj a b | .plus a b =>
      rw [Kernel.Predicate.Definition.meaning, Kernel.Predicate.Definition.meaning,
        bodyClosedMeaning M a (Bool.and_eq_true_iff.mp h).1 rho eta, bodyClosedMeaning M b (Bool.and_eq_true_iff.mp h).2 rho eta]
    | .lolli a b => rw [Kernel.Predicate.Definition.meaning, Kernel.Predicate.Definition.meaning,
        closedMeaning M a (Bool.and_eq_true_iff.mp h).1 rho eta, bodyClosedMeaning M b (Bool.and_eq_true_iff.mp h).2 rho eta]
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a =>
      rw [Kernel.Predicate.Definition.meaning, Kernel.Predicate.Definition.meaning, bodyClosedMeaning M a h rho eta]
end

theorem closedInterp (M : Scoped.SupportedModel S N) {G}
    (a : Kernel.Predicate.Template S N P G) (h : closed a = true)
    (rho eta : ResourceValuation M P) (env : Environment M.toModel G) :
    a.interp M rho env = a.interp M eta env := by
  rw [<- Kernel.Predicate.Template.agreement, <- Kernel.Predicate.Template.agreement, closedMeaning M a h rho eta]

theorem closedFormulaInterp (M : Scoped.SupportedModel S N) {G}
    (a : Kernel.Predicate.Template S N P G) (h : closed a = true)
    (rho : ResourceValuation M P) (env : Environment M.toModel G) :
    interp M (closedFormula a) env = a.interp M rho env := by
  rw [closedFormula, Template.instantiateInterp]
  exact closedInterp M a h _ rho env

/-- Lowering preserves the whole recursive operator at arbitrary valuations.
    This stronger statement justifies equality of least fixed points. -/
theorem lowerEvaluation (M : Scoped.SupportedModel S N) {G}
    (a : Kernel.Predicate.Template S N P G) (h : accepted a = true)
    (rho : ResourceValuation M P) (env : Environment M.toModel G) :
    Body.evaluate M (fun j env => ((rho j).toFun env).predicate.toFun) (lower a h) env = a.interp M rho env := by
  match a with
  | .hole _ _ => rfl
  | .fixed a => exact Template.embedInterp M a env
  | .tensor a b | .conj a b | .plus a b =>
    simp only [lower, Body.evaluate, Kernel.Predicate.Template.interp,
      lowerEvaluation M a (Bool.and_eq_true_iff.mp h).1 rho env, lowerEvaluation M b (Bool.and_eq_true_iff.mp h).2 rho env]
  | .lolli a b => simp only [lower, Body.evaluate, Kernel.Predicate.Template.interp,
      closedFormulaInterp M a (Bool.and_eq_true_iff.mp h).1 rho env,
      lowerEvaluation M b (Bool.and_eq_true_iff.mp h).2 rho env]
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a =>
    simp only [lower, Body.evaluate, Kernel.Predicate.Template.interp, lowerEvaluation M a h rho]
  | .mu b args => exact closedFormulaInterp M (.mu b args) h rho env
termination_by structural a

theorem compileEvaluation (M : Scoped.SupportedModel S N) {G}
    {a : Kernel.Predicate.Template S N P G} {b : Body S N P G} (compiled : compile a = some b)
    (rho : ResourceValuation M P) (env : Environment M.toModel G) :
    Body.evaluate M (fun j env => ((rho j).toFun env).predicate.toFun) b env = a.interp M rho env := by
  let .intro h eq := (compileSome a b).mp compiled
  subst b
  exact lowerEvaluation M a h rho env

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering
