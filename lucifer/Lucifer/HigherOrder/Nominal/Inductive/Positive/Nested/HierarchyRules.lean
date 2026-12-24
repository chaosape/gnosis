import Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested.Hierarchy
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested.Application

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested
open Mutual.Nested
open Kernel.Predicate (Slot)
open Equational
variable {S : Signature} {N : List (Ty S.arity)}

/-- Every level is eliminated, including genuine dependency on enclosing
    blocks. No bound is placed on the number or arities of the blocks. -/
theorem solveToJoint {P : List (List (Ty S.arity))} (h : Hierarchy P) (b : Family S N P) : Entails (solve h b) (definition b) := by
  induction h with
  | nil => intro K k; nomatch k
  | block P tail ih =>
    apply Slots.cases
    . intro K k
      simp only [solve, Slots.joinLeft, outer]
      exact .id
    . intro K k
      simp only [solve, Slots.joinRight]
      exact compose (ih (innerFamily b (outer b)) k) (innerToJoint b k)

theorem jointToSolve {P : List (List (Ty S.arity))} (h : Hierarchy P) (b : Family S N P) : Entails (definition b) (solve h b) := by
  induction h with
  | nil => intro K k; nomatch k
  | block P tail ih =>
    apply Slots.cases
    . intro K k
      simp only [solve, Slots.joinLeft, outer]
      exact .id
    . intro K k
      simp only [solve, Slots.joinRight]
      exact compose (jointToInner b k) (ih (innerFamily b (outer b)) k)

/-- Changing the grouping of one family preserves derivability in both
    directions, with exactly one resource occurrence. -/
theorem regroup {P : List (List (Ty S.arity))} (h k : Hierarchy P) (b : Family S N P) : Entails (solve h b) (solve k b) :=
  fun i => compose (solveToJoint h b i) (jointToSolve k b i)

/-- Induction may use arbitrarily many inner blocks. The inner hierarchy is
    recomputed at the proposed outer invariant, not at the final solution. -/
theorem hierarchyInduction {P Q : List (List (Ty S.arity))} (tail : Hierarchy Q) (b : Family S N (P ++ Q)) (i : Assignment S N P)
    (steps : forall {K} (k : Slot P K), CutFree (parameterWorld K)
      [(b (Slots.left Q k)).fill (Slots.join i (solve tail (innerFamily b i)))] (i k)) :
    Entails (outer b) i := by
  apply outerInduction
  intro K k
  exact compose ((b (Slots.left Q k)).mapProof
    (joinEntails (entailsRefl i) (jointToSolve tail (innerFamily b i))) _) (steps k)

theorem hierarchyFold {P Q : List (List (Ty S.arity))} (tail : Hierarchy Q) (b : Family S N (P ++ Q)) {K} (k : Slot P K) :
    CutFree (parameterWorld K)
      [(b (Slots.left Q k)).fill (Slots.join (outer b) (solve tail (innerFamily b (outer b))))]
      (outer b k) :=
  compose ((b (Slots.left Q k)).mapProof
    (joinEntails (entailsRefl (outer b)) (solveToJoint tail (innerFamily b (outer b)))) _) (outerFold b k)

theorem hierarchyUnfold {P Q : List (List (Ty S.arity))} (tail : Hierarchy Q) (b : Family S N (P ++ Q)) {K} (k : Slot P K) :
    CutFree (parameterWorld K) [outer b k]
      ((b (Slots.left Q k)).fill (Slots.join (outer b) (solve tail (innerFamily b (outer b))))) :=
  compose (outerUnfold b k) ((b (Slots.left Q k)).mapProof
    (joinEntails (entailsRefl (outer b)) (jointToSolve tail (innerFamily b (outer b)))) _)

/-- A client can use any grouped component and any cut-containing producer.
    Residual linear assumptions are preserved as the exact concatenation. -/
theorem hierarchyApply {P K G l m} (h k : Hierarchy P) (b : Family S N P) (i : Slot P K)
    {w : World S N G} (args : Substitution S K G) {gamma delta c}
    (value : Derives l w gamma (substituteFormula args (solve h b i)))
    (client : Derives m w (substituteFormula args (solve k b i) :: delta) c) :
    CutFree w (gamma ++ delta) c := by
  have conversion := instantiateProof (regroup h k b i) w args
  have producer : CutFree w gamma (substituteFormula args (solve k b i)) := by
    simpa only [List.append_nil] using cutAdmissible (d := []) (normalize value) conversion
  exact cutAdmissible producer (normalize client)

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested
