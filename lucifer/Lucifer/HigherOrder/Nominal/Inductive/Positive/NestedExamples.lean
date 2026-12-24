import Lucifer.HigherOrder.Nominal.Inductive.Positive.Examples
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested.HierarchyRules
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested.HierarchySemantics

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Examples
open Kernel.Predicate (Slot)
open Equational
open Mutual.Nested (Hierarchy)
open Quantified (identitySubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)}

def twoBlocks : Hierarchy [K,K] := .block [K] (.block [K] .nil)
def oneBlock : Hierarchy [K,K] := .block [K,K] .nil

theorem continuationRegroup (a : Formula S N K) :
    Nested.Entails (Nested.solve twoBlocks (continuationCycle a)) (Nested.solve oneBlock (continuationCycle a)) :=
  Nested.regroup _ _ _

theorem continuationNestedEliminate (a : Formula S N K) (i : Slot [K,K] K) :
    CutFree (parameterWorld K) [Nested.solve twoBlocks (continuationCycle a) i] (cycleInvariant a i) := by
  have p := cycleEliminate a (parameterWorld K) (identitySubstitution K) i
  simp only [substituteFormulaIdentity] at p
  exact Nested.compose (Nested.solveToJoint twoBlocks (continuationCycle a) i) p

theorem continuationNestedMeaning (M : Scoped.SupportedModel S N) (a : Formula S N K) :
    @Eq (ResourceValuation M [K,K]) (Nested.assignmentMeaning M (Nested.solve twoBlocks (continuationCycle a)))
      (familyLeast M (continuationCycle a)) := Nested.solveMeaning M _ _

/-- A local body can capture an outer recursive predicate under two domains. -/
def capturedContinuation (a : Formula S N K) : Family S N ([K] ++ [K]) := continuationCycle a

theorem capturedInduction (a : Formula S N K) (inv : Assignment S N [K])
    (step : forall {J} (i : Slot [K] J), CutFree (parameterWorld J)
      [((capturedContinuation a) (Mutual.Nested.Slots.left [K] i)).fill
        (Mutual.Nested.Slots.join inv (Nested.inner (capturedContinuation a) inv))] (inv i)) :
    Nested.Entails (Nested.outer (capturedContinuation a)) inv := Nested.outerInduction _ inv step

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Examples
