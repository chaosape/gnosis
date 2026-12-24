import Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Cut

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested
open Mutual.Nested
open Kernel.Predicate (Slot)
open Equational
open Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)}
variable {P Q : List (List (Ty S.arity))}

/-- Pointwise implication uses exactly one formula occurrence. -/
def Entails (i j : Assignment S N P) : Prop :=
  forall {K} (k : Slot P K), CutFree (parameterWorld K) [i k] (j k)

theorem entailsRefl (i : Assignment S N P) : Entails i i := fun _ => .id

theorem compose {K} {w : World S N K} {a b c : Formula S N K}
    (ab : CutFree w [a] b) (bc : CutFree w [b] c) : CutFree w [a] c :=
  cutAdmissible (d := []) ab bc

theorem joinEntails {i j : Assignment S N P} {k l : Assignment S N Q}
    (h : Entails i j) (g : Entails k l) : Entails (Slots.join i k) (Slots.join j l) := by
  apply Slots.cases
  . intro K s
    simpa only [Slots.joinLeft] using h s
  . intro K s
    simpa only [Slots.joinRight] using g s

/-- Induction on the inner family is uniform in all outer parameters. -/
theorem innerInduction (b : Family S N (P ++ Q)) (i : Assignment S N P)
    (j : Assignment S N Q)
    (step : forall {K} (k : Slot Q K),
      CutFree (parameterWorld K) [(b (Slots.right P k)).fill (Slots.join i j)] (j k)) :
    Entails (inner b i) j := by
  intro K k
  have steps : forall {J} (j' : Slot Q J),
      CutFree (parameterWorld J) [(innerFamily b i j').fill j] (j j') := by
    intro J j'
    simpa only [innerFill] using step j'
  simpa only [substituteFormulaIdentity, inner, definition] using
    Positive.induction (innerFamily b i) k (parameterWorld K) (identitySubstitution K) steps

theorem innerFold (b : Family S N (P ++ Q)) (i : Assignment S N P) {K} (k : Slot Q K) :
    CutFree (parameterWorld K) [(b (Slots.right P k)).fill (Slots.join i (inner b i))] (inner b i k) := by
  simpa only [innerFill, inner] using foldFormal (innerFamily b i) k

theorem innerUnfold (b : Family S N (P ++ Q)) (i : Assignment S N P) {K} (k : Slot Q K) :
    CutFree (parameterWorld K) [inner b i k] ((b (Slots.right P k)).fill (Slots.join i (inner b i))) := by
  simpa only [substituteFormulaIdentity, innerFill, inner, definition] using
    Positive.unfold (innerFamily b i) k (parameterWorld K) (identitySubstitution K)

theorem innerMonotone (b : Family S N (P ++ Q)) {i j : Assignment S N P}
    (ij : Entails i j) : Entails (inner b i) (inner b j) := by
  apply innerInduction
  intro K k
  exact compose ((b (Slots.right P k)).mapProof (joinEntails ij (entailsRefl _)) _) (innerFold b j k)

/-- First Bekic direction: the joint inner component is an invariant of the
    parameterized inner family after capturing the joint outer components. -/
theorem innerToJoint (b : Family S N (P ++ Q)) :
    Entails (inner b (outer b)) (jointInner b) := by
  apply innerInduction
  intro K k
  simpa only [joinDefinition, jointInner] using foldFormal b (Slots.right P k)

/-- The reverse direction uses all joint induction obligations. Outer
    obligations transport the first direction before folding. -/
theorem jointToInner (b : Family S N (P ++ Q)) :
    Entails (jointInner b) (inner b (outer b)) := by
  have steps : forall {K} (k : Slot (P ++ Q) K),
      CutFree (parameterWorld K)
        [(b k).fill (Slots.join (outer b) (inner b (outer b)))]
        (Slots.join (outer b) (inner b (outer b)) k) := by
    apply Slots.cases
    . intro K k
      simp only [Slots.joinLeft]
      have transport := (b (Slots.left Q k)).mapProof
        (joinEntails (entailsRefl (outer b)) (innerToJoint b)) (parameterWorld K)
      rw [joinDefinition] at transport
      exact compose transport (foldFormal b (Slots.left Q k))
    . intro K k
      simpa only [Slots.joinRight] using innerFold b (outer b) k
  intro K k
  have h := Positive.induction b (Slots.right P k) (parameterWorld K) (identitySubstitution K) steps
  simpa only [substituteFormulaIdentity, Slots.joinRight, jointInner, definition] using h

/-- Derived nested induction: prove the outer invariant with the inner least
    fixed point evaluated at that invariant. Every outer component is checked. -/
theorem outerInduction (b : Family S N (P ++ Q)) (i : Assignment S N P)
    (step : forall {K} (k : Slot P K),
      CutFree (parameterWorld K) [(b (Slots.left Q k)).fill (Slots.join i (inner b i))] (i k)) :
    Entails (outer b) i := by
  have steps : forall {K} (k : Slot (P ++ Q) K),
      CutFree (parameterWorld K) [(b k).fill (Slots.join i (inner b i))]
        (Slots.join i (inner b i) k) := by
    apply Slots.cases
    . intro K k
      simpa only [Slots.joinLeft] using step k
    . intro K k
      simpa only [Slots.joinRight] using innerFold b i k
  intro K k
  simpa only [substituteFormulaIdentity, Slots.joinLeft, outer, definition] using
    Positive.induction b (Slots.left Q k) (parameterWorld K) (identitySubstitution K) steps

theorem outerFold (b : Family S N (P ++ Q)) {K} (k : Slot P K) :
    CutFree (parameterWorld K)
      [(b (Slots.left Q k)).fill (Slots.join (outer b) (inner b (outer b)))] (outer b k) := by
  have transport := (b (Slots.left Q k)).mapProof
    (joinEntails (entailsRefl (outer b)) (innerToJoint b)) (parameterWorld K)
  rw [joinDefinition] at transport
  exact compose transport (foldFormal b (Slots.left Q k))

theorem outerUnfold (b : Family S N (P ++ Q)) {K} (k : Slot P K) :
    CutFree (parameterWorld K) [outer b k]
      ((b (Slots.left Q k)).fill (Slots.join (outer b) (inner b (outer b)))) := by
  have transport := (b (Slots.left Q k)).mapProof
    (joinEntails (entailsRefl (outer b)) (jointToInner b)) (parameterWorld K)
  rw [joinDefinition] at transport
  have unfolds := Positive.unfold b (Slots.left Q k) (parameterWorld K) (identitySubstitution K)
  simp only [substituteFormulaIdentity] at unfolds
  exact compose unfolds transport

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested
