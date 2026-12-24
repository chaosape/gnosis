import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic.Family
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction.Rules

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
open Kernel.Predicate (Slot)
open Equational
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Rules mention the original input equations, not a reconstructed surrogate. -/
theorem sourceFold (f : Kernel.Predicate.Family.System S N P) (h : check f = true) {K} (i : Slot P K) :
    CutFree (parameterWorld K) [Template.instantiate (result f h) (f.body i)] (result f h i) := by
  simpa only [sourceBody, result] using Extraction.sourceFold (plan f h).specification (plan f h).accepted i

theorem sourceUnfold (f : Kernel.Predicate.Family.System S N P) (h : check f = true) {K} (i : Slot P K) :
    CutFree (parameterWorld K) [result f h i] (Template.instantiate (result f h) (f.body i)) := by
  simpa only [sourceBody, result] using Extraction.sourceUnfold (plan f h).specification (plan f h).accepted i

theorem sourceInduction (f : Kernel.Predicate.Family.System S N P) (h : check f = true) (inv : Assignment S N P)
    (steps : forall {K} (i : Slot P K), CutFree (parameterWorld K) [Template.instantiate inv (f.body i)] (inv i)) :
    Nested.Entails (result f h) inv :=
  Extraction.sourceInduction (plan f h).specification (plan f h).accepted inv
    (fun i => by simpa only [sourceBody] using steps i)

theorem sourceIntro (f : Kernel.Predicate.Family.System S N P) (h : check f = true)
    {K G m} (i : Slot P K) {w : World S N G} (args : Substitution S K G) {gamma}
    (producer : Derives m w gamma (substituteFormula args (Template.instantiate (result f h) (f.body i)))) :
    CutFree w gamma (substituteFormula args (result f h i)) := by
  have fold := instantiateProof (sourceFold f h i) w args
  simpa only [List.append_nil] using cutAdmissible (d := []) (Nested.normalize producer) fold

theorem sourceEliminate (f : Kernel.Predicate.Family.System S N P) (h : check f = true) (inv : Assignment S N P)
    {K G m n} (i : Slot P K) {w : World S N G} {args args' : Substitution S K G} {delta c}
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J) [Template.instantiate inv (f.body j)] (inv j))
    (equal : SubstitutionsEqual w args args')
    (client : Derives n w (substituteFormula args' (inv i) :: delta) c) :
    CutFree w (substituteFormula args (result f h i) :: delta) c :=
  Extraction.sourceEliminate (plan f h).specification (plan f h).accepted inv i
    (fun j => by simpa only [sourceBody] using steps j) equal client

theorem sourceApply (f : Kernel.Predicate.Family.System S N P) (h : check f = true) (inv : Assignment S N P)
    {K G l m n} (i : Slot P K) {w : World S N G} {args args' : Substitution S K G} {gamma delta c}
    (producer : Derives l w gamma (substituteFormula args (result f h i)))
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J) [Template.instantiate inv (f.body j)] (inv j))
    (equal : SubstitutionsEqual w args args')
    (client : Derives n w (substituteFormula args' (inv i) :: delta) c) : CutFree w (gamma ++ delta) c :=
  cutAdmissible (Nested.normalize producer) (sourceEliminate f h inv i steps equal client)

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
