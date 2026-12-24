import Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested.Hierarchy
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested.Semantics

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested
open Mutual.Nested
open Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Independent resource semantics for arbitrary finite nesting. Every
    hierarchical solution agrees with the joint least fixed point. -/
theorem solveMeaning (M : Scoped.SupportedModel S N) {P : List (List (Ty S.arity))} (h : Hierarchy P) (b : Family S N P) :
    @Eq (ResourceValuation M P) (assignmentMeaning M (solve h b)) (familyLeast M b) := by
  induction h with
  | nil => funext K k; nomatch k
  | block P tail ih =>
    funext K k
    apply Slots.cases (X := fun k => assignmentMeaning M (solve (.block P tail) b) k = familyLeast M b k) _ _ k
    . intro K k
      simp only [assignmentMeaning, solve, Slots.joinLeft, outer]
      exact congrArg (fun p : ResourceValuation M _ => p (Slots.left _ k)) (definitionMeaning M b)
    . intro K k
      simp only [assignmentMeaning, solve, Slots.joinRight]
      have ihAt := congrArg (fun p : ResourceValuation M _ => p k) (ih (innerFamily b (outer b)))
      have captured := congrArg (fun p : ResourceValuation M _ => p k) (definitionMeaning M (innerFamily b (outer b)))
      have bekic := congrArg (fun p : ResourceValuation M _ => p k) (jointInnerMeaning M b)
      have joint := congrArg (fun p : ResourceValuation M _ => p (Slots.right P k)) (definitionMeaning M b)
      exact ihAt.trans (captured.symm.trans (bekic.symm.trans joint))

theorem regroupMeaning (M : Scoped.SupportedModel S N) {P : List (List (Ty S.arity))} (h k : Hierarchy P) (b : Family S N P) :
    @Eq (ResourceValuation M P) (assignmentMeaning M (solve h b)) (assignmentMeaning M (solve k b)) :=
  (solveMeaning M h b).trans (solveMeaning M k b).symm

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested
