import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Naturality
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Body

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
open Inductive.Kernel.Predicate (Slot)
open Inductive.Mutual.Nested
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P : List (List (Ty S.arity))} {G K : List (Ty S.arity)}

theorem patternFill {R P G sign} (a : Inductive.Positive.Pattern S N R sign G)
    (v : Inductive.Positive.Assignment S N R) :
    embed (P := P) (a.fill v) = (pattern a).replace (instantiate (values v)) := by
  match a with
  | .recur i args =>
    simp only [Inductive.Positive.Pattern.fill, pattern, Formula.replace, instantiate, Slots.joinLeft]
    exact (embedSubstitution (v i) args).trans (raiseOpen (fun j => embed (v j)) i args).symm
  | .fixed a => exact (embedReplace a _).symm
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [Inductive.Positive.Pattern.fill, embed, pattern, Formula.replace, patternFill a, patternFill b]
  | .bang a => simp only [Inductive.Positive.Pattern.fill, embed, pattern, Formula.replace, patternFill a]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [Inductive.Positive.Pattern.fill, embed, pattern, Formula.replace, patternFill a,
      instantiateMapTerms, valuesSubstitute]
termination_by structural a

theorem familyFill (b : Inductive.Positive.Family S N R) (v : Inductive.Positive.Assignment S N R) (i : Slot R K) :
    fill (bodies (P := P) (G := G) b) (values v) i =
      (embed ((b i).fill v)).substitute (formalArguments K G) := by
  rw [patternFill, Formula.replaceSubstitute, instantiateMapTerms, valuesSubstitute]
  change ((pattern (b i)).substitute _).replace _ = _
  rw [instantiateMapTerms, valuesSubstitute]

theorem valuesDefinition (b : Inductive.Positive.Family S N R) :
    @Eq (Replacement S N R P G) (values (Inductive.Positive.definition b)) (least (bodies b)) := by
  funext K i
  change (leastAt (bodies b) i (identitySubstitution K)).substitute (formalArguments K G) =
    leastAt (Family.substitute (bodies b) (captureArguments K G)) i (formalArguments K G)
  rw [leastAtSubstitute, bodiesSubstitute, bodiesSubstitute]
  congr 1

theorem constructorBody (b : Inductive.Positive.Family S N R) (i : Slot R K) (args : Substitution S K G) :
    embed (P := P) (Inductive.Positive.substituteFormula args ((b i).fill (Inductive.Positive.definition b))) =
      (fill (bodies b) (least (bodies b)) i).openArguments args := by
  rw [<- valuesDefinition, familyFill, embedSubstitution]
  exact (raiseOpen (fun j => embed ((b j).fill (Inductive.Positive.definition b))) i args).symm

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
