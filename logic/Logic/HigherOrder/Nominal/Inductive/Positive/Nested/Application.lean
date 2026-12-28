import Logic.HigherOrder.Nominal.Inductive.Positive.Nested.Rules

namespace Logic.HigherOrder.Nominal.Inductive.Positive.Nested
open Mutual.Nested
open Kernel.Predicate (Slot)
open Equational
variable {S : Signature} {N : List (Ty S.arity)}
variable {P Q : List (List (Ty S.arity))}

/-- Derived rules accept premises in either proof mode and return a proof
    without cuts. This is proof existence, not executable cut elimination. -/
theorem eliminateCuts {G m} {w : World S N G} {g c} (proof : Derives m w g c) : CutFree w g c := by
  cases m with
  | free => exact proof
  | full => exact cutElimination proof

theorem outerFoldAt (b : Family S N (P ++ Q)) {K G} (k : Slot P K)
    (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args ((b (Slots.left Q k)).fill (Slots.join (outer b) (inner b (outer b))))]
      (substituteFormula args (outer b k)) := instantiateProof (outerFold b k) w args

theorem outerUnfoldAt (b : Family S N (P ++ Q)) {K G} (k : Slot P K)
    (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (outer b k)]
      (substituteFormula args ((b (Slots.left Q k)).fill (Slots.join (outer b) (inner b (outer b))))) :=
  instantiateProof (outerUnfold b k) w args

theorem innerToJointAt (b : Family S N (P ++ Q)) {K G} (k : Slot Q K)
    (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (inner b (outer b) k)]
      (substituteFormula args (jointInner b k)) := instantiateProof (innerToJoint b k) w args

theorem jointToInnerAt (b : Family S N (P ++ Q)) {K G} (k : Slot Q K)
    (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (jointInner b k)]
      (substituteFormula args (inner b (outer b) k)) := instantiateProof (jointToInner b k) w args

/-- Introduction preserves the complete supplied linear context. -/
theorem outerIntro (b : Family S N (P ++ Q)) {K G m} (k : Slot P K)
    {w : World S N G} (args : Substitution S K G) {gamma}
    (proof : Derives m w gamma
      (substituteFormula args ((b (Slots.left Q k)).fill (Slots.join (outer b) (inner b (outer b)))))) :
    CutFree w gamma (substituteFormula args (outer b k)) := by
  simpa only [List.append_nil] using cutAdmissible (d := []) (eliminateCuts proof) (outerFoldAt b k w args)

/-- Elimination checks all outer invariant steps. Inner steps are discharged
    by the actual inner folds; no ambient resources enter those obligations.
    Equality of argument tuples is evidence in the same shared nominal world. -/
theorem outerEliminate (b : Family S N (P ++ Q)) (i : Assignment S N P)
    {K G m n} (k : Slot P K) {w : World S N G} {args args' : Substitution S K G} {delta c}
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J)
      [(b (Slots.left Q j)).fill (Slots.join i (inner b i))] (i j))
    (equal : SubstitutionsEqual w args args')
    (client : Derives n w (substituteFormula args' (i k) :: delta) c) :
    CutFree w (substituteFormula args (outer b k) :: delta) c := by
  have ih := instantiateProof (outerInduction b i (fun j => eliminateCuts (steps j)) k) w args'
  have same : CutFree w [substituteFormula args (outer b k)] (substituteFormula args' (outer b k)) :=
    muEquality w b (Slots.left Q k) args args' equal
  exact cutAdmissible (compose same ih) (eliminateCuts client)

/-- The principal derived cut uses the actual introduction context exactly
    once and retains every residual client occurrence, including duplicates. -/
theorem outerApply (b : Family S N (P ++ Q)) (i : Assignment S N P)
    {K G l m n} (k : Slot P K) {w : World S N G} {args args' : Substitution S K G} {gamma delta c}
    (value : Derives l w gamma (substituteFormula args (outer b k)))
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J)
      [(b (Slots.left Q j)).fill (Slots.join i (inner b i))] (i j))
    (equal : SubstitutionsEqual w args args')
    (client : Derives n w (substituteFormula args' (i k) :: delta) c) :
    CutFree w (gamma ++ delta) c :=
  cutAdmissible (eliminateCuts value) (outerEliminate b i k steps equal client)

end Logic.HigherOrder.Nominal.Inductive.Positive.Nested
