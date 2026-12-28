import Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.Family
import Logic.HigherOrder.Nominal.Inductive.Mutual.Nested.Application

namespace Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering
open Kernel.Predicate (Slot)
open Equational
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Source-language fold is a derivation in the existing checked kernel. -/
theorem sourceFold (f : Kernel.Predicate.Family.System S N P) (h : checkFamily f = true)
    {K G} (i : Slot P K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (Template.instantiate (definition (lowerFamily f h)) (f.body i))]
      (.mu (lowerFamily f h) i args) := by
  simpa only [lowerFamilyFill] using fold (lowerFamily f h) i w args

theorem sourceUnfold (f : Kernel.Predicate.Family.System S N P) (h : checkFamily f = true)
    {K G} (i : Slot P K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [.mu (lowerFamily f h) i args]
      (substituteFormula args (Template.instantiate (definition (lowerFamily f h)) (f.body i))) := by
  simpa only [lowerFamilyFill] using unfold (lowerFamily f h) i w args

/-- Every source invariant obligation is checked. Equal actual arguments
    are evidence in the same shared world, not a family renaming. -/
theorem sourceEliminate (f : Kernel.Predicate.Family.System S N P) (h : checkFamily f = true)
    (inv : Assignment S N P) {K G m n} (i : Slot P K) {w : World S N G}
    {args args' : Substitution S K G} {delta c}
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J) [Template.instantiate inv (f.body j)] (inv j))
    (equal : SubstitutionsEqual w args args')
    (client : Derives n w (substituteFormula args' (inv i) :: delta) c) :
    CutFree w (.mu (lowerFamily f h) i args :: delta) c := by
  apply Derives.muL (I := inv) _ equal (Nested.eliminateCuts client)
  intro J j
  simpa only [lowerFamilyFill] using Nested.eliminateCuts (steps j)

theorem sourceIntro (f : Kernel.Predicate.Family.System S N P) (h : checkFamily f = true)
    {K G m} (i : Slot P K) {w : World S N G} (args : Substitution S K G) {gamma}
    (value : Derives m w gamma (substituteFormula args (Template.instantiate (definition (lowerFamily f h)) (f.body i)))) :
    CutFree w gamma (.mu (lowerFamily f h) i args) := by
  apply Derives.muR
  simpa only [lowerFamilyFill] using Nested.eliminateCuts value

theorem sourceApply (f : Kernel.Predicate.Family.System S N P) (h : checkFamily f = true)
    (inv : Assignment S N P) {K G l m n} (i : Slot P K) {w : World S N G}
    {args args' : Substitution S K G} {gamma delta c}
    (value : Derives l w gamma (.mu (lowerFamily f h) i args))
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J) [Template.instantiate inv (f.body j)] (inv j))
    (equal : SubstitutionsEqual w args args')
    (client : Derives n w (substituteFormula args' (inv i) :: delta) c) :
    CutFree w (gamma ++ delta) c :=
  cutAdmissible (Nested.eliminateCuts value) (sourceEliminate f h inv i steps equal client)

end Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering
