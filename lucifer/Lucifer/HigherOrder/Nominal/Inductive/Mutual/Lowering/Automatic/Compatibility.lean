import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic.Rules
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic.Coverage
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction.Comparison
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Rules

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
open Kernel.Predicate (Slot)
open Nested
open Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

theorem manualEquivalent (s : Extraction.Specification S N P Q) (h : Extraction.check s = true)
    (ok : check (Extraction.source s h) = true) :
    Entails (result (Extraction.source s h) ok) (Extraction.result s h) /\
      Entails (Extraction.result s h) (result (Extraction.source s h) ok) :=
  Extraction.equivalent (plan (Extraction.source s h) ok).specification (plan (Extraction.source s h) ok).accepted
    s h (fun i => sourceBody (Extraction.source s h) ok i)

/-- Automatic discovery preserves the original direct compiler's proofs,
    although their compiled declarations need not be syntactically identical. -/
theorem directEquivalent (f : Kernel.Predicate.Family.System S N P) (h : checkFamily f = true) :
    Entails (result f (directFamilySupported f h)) (definition (lowerFamily f h)) /\
      Entails (definition (lowerFamily f h)) (result f (directFamilySupported f h)) := by
  constructor
  . apply sourceInduction
    intro K i
    simpa only [substituteFormulaIdentity, definition] using
      Lowering.sourceFold f h i (parameterWorld K) (identitySubstitution K)
  . intro K i
    have steps := fun {J} (j : Slot P J) => sourceFold f (directFamilySupported f h) j
    have proof := Lowering.sourceEliminate f h (result f (directFamilySupported f h)) i steps
      (w := parameterWorld K) (args := identitySubstitution K) (args' := identitySubstitution K)
      (fun _ => .refl _) (Derives.id (A := substituteFormula (identitySubstitution K) (result f (directFamilySupported f h) i)) (m := .free))
    simpa only [substituteFormulaIdentity, definition] using proof

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
