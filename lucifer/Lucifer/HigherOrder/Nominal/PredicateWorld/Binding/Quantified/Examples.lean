import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Principal
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Soundness
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Examples

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Examples
open Lucifer.Nominal (Bag Name)
open Lucifer.Nominal.Sets
variable {S : Signature} {N : List (Ty S.arity)}

theorem polymorphicIdentity {P G K} (h : History S N P G) (a : Formula S N (K :: P) G) :
    CutFree h [] (.allPred K (.lolli a a)) := .allPredR (.lolliR .id)

theorem universalElimination {P G K} (h : History S N P G) (a : Formula S N (K :: P) G)
    (value : Formula S N P (K ++ G)) : CutFree h [.allPred K a] (a.instantiatePredicate value) :=
  .allPredL value .id

theorem existentialIntroduction {P G K} (h : History S N P G) (a : Formula S N (K :: P) G)
    (value : Formula S N P (K ++ G)) : CutFree h [a.instantiatePredicate value] (.exPred K a) := .exPredR value .id

def polyIdentity (S : Signature) (N : List (Ty S.arity)) : Formula S N [] [] :=
  .allPred [] (.lolli (Binding.Examples.nullary .here) (Binding.Examples.nullary .here))

theorem nullaryInstantiation {P G} (value : Formula S N P G) :
    (Binding.Examples.nullary .here : Formula S N ([] :: P) G).instantiatePredicate value = value := by
  change value.substitute (Lucifer.HigherOrder.Quantified.identitySubstitution G) = value
  exact value.substituteIdentity

/-- The witness is itself predicate-quantified. No predicative restriction
    on instantiation is hidden in the judgment. -/
theorem impredicativeSelfInstance : CutFree (S := S) (N := N) .empty [polyIdentity S N]
    (.lolli (polyIdentity S N) (polyIdentity S N)) := by
  have p := universalElimination (.empty : History S N [] [])
    (.lolli (Binding.Examples.nullary .here) (Binding.Examples.nullary .here)) (polyIdentity S N)
  change CutFree _ _ (.lolli ((Binding.Examples.nullary .here).instantiatePredicate (polyIdentity S N))
    ((Binding.Examples.nullary .here).instantiatePredicate (polyIdentity S N))) at p
  rw [nullaryInstantiation] at p
  exact p

theorem impredicativeCut : Provable (S := S) (N := N) .empty []
    (.lolli (polyIdentity S N) (polyIdentity S N)) :=
  .cut rfl ((polymorphicIdentity .empty (Binding.Examples.nullary .here)).ofCutFree .full)
    (impredicativeSelfInstance.ofCutFree .full)

theorem impredicativeCutFree : CutFree (S := S) (N := N) .empty []
    (.lolli (polyIdentity S N) (polyIdentity S N)) := .lolliR .id

theorem consistency : Not (Provable (S := S) (N := N) .empty [] (.fixed .zero)) := by
  intro p
  exact soundness p (scopedBagModel S N) (emptyValuation _) PUnit.unit True.intro Bag.empty rfl

theorem noUniversalResource : Not (Provable (S := S) (N := N) .empty []
    (.allPred [] (Binding.Examples.nullary .here))) := by
  intro p
  exact Binding.Examples.allPredicateFalse (scopedBagModel S N) Bag.empty
    (soundness p (scopedBagModel S N) (emptyValuation _) PUnit.unit True.intro Bag.empty rfl)

theorem noDuplication : Not (Provable (S := S) (N := N) (.predicate [] .empty)
    [Binding.Examples.nullary .here] (.tensor (Binding.Examples.nullary .here) (Binding.Examples.nullary .here))) := by
  intro p
  apply Binding.Examples.duplicatedNullaryFails (S := S) (N := N) 0
  intro r member
  apply soundness p (scopedBagModel S N) (cons (ownedPredicate S N 0) (emptyValuation _)) PUnit.unit True.intro r
  rw [interpContextSingleton]
  exact member

theorem noDiscard : Not (Provable (S := S) (N := N) (.predicate [] .empty)
    [Binding.Examples.nullary .here] (.fixed .one)) := by
  intro p
  apply BagModel.noDiscard 0
  intro r member
  apply soundness p (scopedBagModel S N) (cons (ownedPredicate S N 0) (emptyValuation _)) PUnit.unit True.intro r
  rw [interpContextSingleton]
  exact member

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Examples
