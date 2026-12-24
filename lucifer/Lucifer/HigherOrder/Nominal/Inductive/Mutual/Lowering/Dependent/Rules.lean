import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.Application

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
open Kernel.Predicate (Slot)
open Nested
open Equational
open Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

theorem foldSteps (c : Chain S N P Q) (rho : Assignment S N P) {K} (i : Slot Q K) :
    CutFree (parameterWorld K) [(bodies c i).fill (Slots.join rho (formulas c rho))] (formulas c rho i) := by
  induction c with
  | nil => nomatch i
  | cons tail b h ih =>
    cases i with
    | here =>
      rw [headFill]
      change CutFree (parameterWorld _)
        [(Template.instantiateBody (Slots.join rho (formulas tail rho)) b).fill
          (Single.singleAssignment (definition (Single.singleFamily (Template.instantiateBody (Slots.join rho (formulas tail rho)) b)) .here))] _
      rw [Single.singleDefinition]
      exact foldFormal _ .here
    | there j =>
      rw [tailFill]
      exact ih j

/-- Sequential source induction proves leastness of the whole local group.
    The earlier local invariants are transported positively into the newest
    body's step, using every resource occurrence exactly once. -/
theorem least (c : Chain S N P Q) (rho : Assignment S N P) (eta : Assignment S N Q)
    (steps : forall {K} (i : Slot Q K), CutFree (parameterWorld K)
      [(bodies c i).fill (Slots.join rho eta)] (eta i)) : Entails (formulas c rho) eta := by
  induction c with
  | nil => intro K i; nomatch i
  | cons tail b h ih =>
    have tailSteps := fun {J} (j : Slot _ J) => by
      have p := steps (.there j)
      rw [tailFill] at p
      exact p
    have tailIH : Entails (formulas tail rho) (fun j => eta (.there j)) := ih (fun j => eta (.there j)) tailSteps
    intro K i
    cases i with
    | here =>
      have related : Entails (cons (eta .here) (formulas tail rho)) eta := by
        intro J j
        cases j with
        | here => exact .id
        | there j => exact tailIH j
      have transport := (bodies (.cons tail b h) .here).mapProof
        (joinEntails (entailsRefl rho) related) (parameterWorld _)
      rw [headFill] at transport
      have step := compose transport (steps .here)
      refine Derives.muL (I := Single.singleAssignment (eta .here)) ?_ (fun _ => .refl _) ?_
      . intro J j
        cases j with
        | here => exact step
        | there j => nomatch j
      . change CutFree (parameterWorld _) [substituteFormula (identitySubstitution _) (eta .here)] (eta .here)
        rw [substituteFormulaIdentity]
        exact .id
    | there j => exact tailIH j

theorem innerToFormulas (c : Chain S N P Q) (rho : Assignment S N P) :
    Entails (inner (joint c) rho) (formulas c rho) := by
  have steps : forall {K} (i : Slot Q K), CutFree (parameterWorld K)
      [(innerFamily (joint c) rho i).fill (formulas c rho)] (formulas c rho i) := by
    intro K i
    rw [innerFill, joint, Slots.joinRight]
    exact foldSteps c rho i
  intro K i
  simpa only [substituteFormulaIdentity, inner, definition] using
    Mutual.induction (innerFamily (joint c) rho) i (parameterWorld K) (identitySubstitution K) steps

theorem formulasToInner (c : Chain S N P Q) (rho : Assignment S N P) :
    Entails (formulas c rho) (inner (joint c) rho) := by
  apply least
  intro K i
  simpa only [joint, Slots.joinRight] using innerFold (joint c) rho i

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
