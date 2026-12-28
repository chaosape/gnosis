import Logic.HigherOrder.Nominal.Inductive.Positive.Specification
import Logic.HigherOrder.Nominal.Inductive.Positive.Cut

namespace Logic.HigherOrder.Nominal.Inductive.Positive.Specification
open Equational
open Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

theorem eliminateCuts {G m} {w : World S N G} {g c} (p : Derives m w g c) : CutFree w g c := by
  cases m with
  | free => exact p
  | full => exact cutElimination p

theorem sourceFold (f : Equations S N P) (h : check f = true) {K} (i : Slot P K) :
    CutFree (parameterWorld K) [(f i).fill (result f h)] (result f h i) := by
  simpa only [prepareFill, substituteFormulaIdentity, result, definition] using
    Positive.fold (prepare f h) i (parameterWorld K) (Quantified.identitySubstitution K)

theorem sourceUnfold (f : Equations S N P) (h : check f = true) {K} (i : Slot P K) :
    CutFree (parameterWorld K) [result f h i] ((f i).fill (result f h)) := by
  simpa only [prepareFill, substituteFormulaIdentity, result, definition] using
    Positive.unfold (prepare f h) i (parameterWorld K) (Quantified.identitySubstitution K)

theorem sourceInduction (f : Equations S N P) (h : check f = true) (inv : Assignment S N P)
    (steps : forall {K} (i : Slot P K), CutFree (parameterWorld K) [(f i).fill inv] (inv i)) :
    forall {K} (i : Slot P K), CutFree (parameterWorld K) [result f h i] (inv i) := by
  intro K i
  have p := Positive.induction (prepare f h) i (parameterWorld K) (Quantified.identitySubstitution K)
    (fun j => by simpa only [prepareFill] using steps j)
  simpa only [substituteFormulaIdentity, result, definition] using p

theorem sourceEliminate (f : Equations S N P) (h : check f = true) (inv : Assignment S N P)
    {K G m n} (i : Slot P K) {w : World S N G} {args args' : Substitution S K G} {delta c}
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J) [(f j).fill inv] (inv j))
    (equal : SubstitutionsEqual w args args') (client : Derives n w (substituteFormula args' (inv i) :: delta) c) :
    CutFree w (substituteFormula args (result f h i) :: delta) c := by
  apply Derives.muL (I := inv) _ equal (eliminateCuts client)
  intro J j
  simpa only [prepareFill] using eliminateCuts (steps j)

theorem sourceApply (f : Equations S N P) (h : check f = true) (inv : Assignment S N P)
    {K G l m n} (i : Slot P K) {w : World S N G} {args args' : Substitution S K G} {gamma delta c}
    (producer : Derives l w gamma (substituteFormula args (result f h i)))
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J) [(f j).fill inv] (inv j))
    (equal : SubstitutionsEqual w args args') (client : Derives n w (substituteFormula args' (inv i) :: delta) c) :
    CutFree w (gamma ++ delta) c :=
  cutAdmissible (eliminateCuts producer) (sourceEliminate f h inv i steps equal client)

end Logic.HigherOrder.Nominal.Inductive.Positive.Specification
