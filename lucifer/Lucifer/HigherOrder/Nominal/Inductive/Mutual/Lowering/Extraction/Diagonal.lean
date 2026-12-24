import Lucifer.HigherOrder.Nominal.Inductive.Mutual.SemanticLaws

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction
open Lucifer.Nominal.Sets
open Kernel.Predicate (Slot valuationSpace)
variable {S : Signature} {N : List (Ty S.arity)} {Q : List (List (Ty S.arity))}

/-- A supported family operator whose coordinates are independent has the
    coordinatewise least fixed point. No syntactic representation is assumed. -/
theorem diagonalLeast (M : Scoped.SupportedModel S N)
    (f : Map (valuationSpace M Q) (valuationSpace M Q))
    (g : {K : List (Ty S.arity)} -> Slot Q K -> Map (predicateSpace M K) (predicateSpace M K))
    (mf : Kernel.Predicate.Family.Monotone M f)
    (mg : forall {K} (j : Slot Q K), M.action.RelationMonotone (M.toModel.envSpace K) (g j))
    (agree : forall (v : ResourceValuation M Q) {K} (j : Slot Q K), f.toFun v j = (g j).toFun (v j)) {K} (j : Slot Q K) :
    Kernel.Predicate.Family.least M f j = M.action.relationLeast (M.toModel.envSpace K) (g j) := by
  apply M.action.relationBelowAntisymm
  . let inv : ResourceValuation M Q := fun {L} i => M.action.relationLeast (M.toModel.envSpace L) (g i)
    have h : Kernel.Predicate.Family.Below M (Kernel.Predicate.Family.least M f) inv := by
      apply Kernel.Predicate.Family.leastInduction
      intro L i env r hr
      change ((f.toFun (@inv) i).toFun env).predicate.toFun r at hr
      rw [agree inv i] at hr
      exact M.action.relationLeastFold _ (g i) (mg i) env r hr
    exact h j
  . apply M.action.relationLeastInduction
    intro env r hr
    rw [<- agree] at hr
    have eq := congrArg (fun v : ResourceValuation M Q => v j) (Kernel.Predicate.Family.leastFixed M f mf)
    rw [eq] at hr
    exact hr

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction
