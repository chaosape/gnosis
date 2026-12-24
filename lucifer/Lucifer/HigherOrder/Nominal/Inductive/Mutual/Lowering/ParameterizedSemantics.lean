import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Parameterized
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.FamilySemantics

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Parameterized
open Lucifer.Nominal.Sets
open Kernel.Predicate (Slot)
open Nested
variable {S : Signature} {N : List (Ty S.arity)} {Q P : List (List (Ty S.arity))}

/-- The source meaning takes a supplied supported parameter valuation and
    solves only the recursive coordinates. -/
def meaning (M : Scoped.SupportedModel S N) (source : Source S N Q P) (h : check source = true)
    (params : ResourceValuation M Q) : ResourceValuation M P :=
  (Nested.Resource.innerMap M ((auxiliary source h).operator M)).toFun params

theorem familyMeaning (M : Scoped.SupportedModel S N) (source : Source S N Q P)
    (h : check source = true) (params : Assignment S N Q) :
    @Eq (ResourceValuation M P) (familyLeast M (family source h params))
      (meaning M source h (Nested.assignmentMeaning M params)) := by
  have agree := Nested.innerMeaning M (lowerFamily (auxiliary source h) (auxiliaryAccepted source h)) params
  change @Eq (ResourceValuation M P) (Nested.assignmentMeaning M (definition (family source h params))) _ at agree
  rw [Nested.definitionMeaning, lowerFamilyOperator] at agree
  exact agree

theorem compileMeaning (M : Scoped.SupportedModel S N) (source : Source S N Q P)
    (params : Assignment S N Q) (b : Family S N P) (compiled : compile source params = some (@b)) :
    exists h : check source = true, @Eq (ResourceValuation M P)
      (familyLeast M b) (meaning M source h (Nested.assignmentMeaning M params)) := by
  let .intro h eq := (compileSome source params b).mp compiled
  exact .intro h (by rw [<- eq]; exact familyMeaning M source h params)

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Parameterized
