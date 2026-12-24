import Lucifer.HigherOrder.Nominal.Inductive.Mutual.SemanticLaws

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedRoot
open Lucifer.Nominal.Sets
open Kernel.Predicate (Slot valuationSpace)
variable {S : Signature} {N : List (Ty S.arity)}

private def singleton {A : Type} {a : A} {X : A -> Type} (x : X a) : {b : A} -> Slot [a] b -> X b :=
  fun i => match i with | .here => x | .there j => nomatch j

/-- Singleton projection commutes with least fixed points for arbitrary
    supported operators. The proof has no representability assumption. -/
theorem singletonOperator (M : Scoped.SupportedModel S N) {K}
    (f : Map (valuationSpace M [K]) (valuationSpace M [K]))
    (g : Map (predicateSpace M K) (predicateSpace M K))
    (mf : Kernel.Predicate.Family.Monotone M f) (mg : M.action.RelationMonotone (M.toModel.envSpace K) g)
    (agree : forall v : ResourceValuation M [K], f.toFun v .here = g.toFun (v .here)) :
    Kernel.Predicate.Family.least M f .here = M.action.relationLeast (M.toModel.envSpace K) g := by
  apply M.action.relationBelowAntisymm
  . let inv : ResourceValuation M [K] := singleton (X := fun J => (predicateSpace M J).Carrier) (M.action.relationLeast (M.toModel.envSpace K) g)
    have h : Kernel.Predicate.Family.Below M (Kernel.Predicate.Family.least M f) inv := by
      apply Kernel.Predicate.Family.leastInduction
      intro J j env r hr
      cases j with
      | here =>
        change ((f.toFun (@inv) .here).toFun env).predicate.toFun r at hr
        rw [agree inv] at hr
        exact M.action.relationLeastFold _ g mg env r hr
      | there j => nomatch j
    exact h .here
  . apply M.action.relationLeastInduction
    intro env r hr
    rw [<- agree] at hr
    have h := congrArg (fun v : ResourceValuation M [K] => v .here) (Kernel.Predicate.Family.leastFixed M f mf)
    rw [h] at hr
    exact hr

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedRoot
