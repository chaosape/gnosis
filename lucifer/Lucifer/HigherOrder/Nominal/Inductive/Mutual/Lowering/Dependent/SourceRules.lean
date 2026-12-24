import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent.Source
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent.Rules
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template.Variance

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
open Kernel.Predicate (Slot)
open Nested
open Equational
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

theorem targetToFormulas (s : Specification S N P Q) (h : check s = true) (rho : Assignment S N P) :
    Entails (inner (target s h) rho) (formulas s.chain rho) := by
  change Entails (definition (innerFamily (target s h) rho)) _
  rw [targetInner]
  exact innerToFormulas s.chain rho

theorem formulasToTarget (s : Specification S N P Q) (h : check s = true) (rho : Assignment S N P) :
    Entails (formulas s.chain rho) (inner (target s h) rho) := by
  change Entails _ (definition (innerFamily (target s h) rho))
  rw [targetInner]
  exact formulasToInner s.chain rho

theorem contextToSource (s : Specification S N P Q) (h : check s = true) (rho : Assignment S N P) {K} (i : Slot P K) :
    CutFree (parameterWorld K) [((target s h) (Slots.left Q i)).fill (Slots.join rho (inner (target s h) rho))]
      (Template.instantiate rho ((source s h).body i)) := by
  rw [target, Slots.joinLeft, lowerFill, sourceFill]
  exact Template.positiveMap _ (acceptedPositive _ (contextAccepted s h i))
    (joinEntails (entailsRefl rho) (targetToFormulas s h rho)) _

theorem sourceToContext (s : Specification S N P Q) (h : check s = true) (rho : Assignment S N P) {K} (i : Slot P K) :
    CutFree (parameterWorld K) [Template.instantiate rho ((source s h).body i)]
      (((target s h) (Slots.left Q i)).fill (Slots.join rho (inner (target s h) rho))) := by
  rw [target, Slots.joinLeft, lowerFill, sourceFill]
  exact Template.positiveMap _ (acceptedPositive _ (contextAccepted s h i))
    (joinEntails (entailsRefl rho) (formulasToTarget s h rho)) _

theorem sourceFold (s : Specification S N P Q) (h : check s = true) {K} (i : Slot P K) :
    CutFree (parameterWorld K) [Template.instantiate (result s h) ((source s h).body i)] (result s h i) :=
  compose (sourceToContext s h (result s h) i) (outerFold (target s h) i)

theorem sourceUnfold (s : Specification S N P Q) (h : check s = true) {K} (i : Slot P K) :
    CutFree (parameterWorld K) [result s h i] (Template.instantiate (result s h) ((source s h).body i)) :=
  compose (outerUnfold (target s h) i) (contextToSource s h (result s h) i)

theorem sourceInduction (s : Specification S N P Q) (h : check s = true) (inv : Assignment S N P)
    (steps : forall {K} (i : Slot P K), CutFree (parameterWorld K) [Template.instantiate inv ((source s h).body i)] (inv i)) :
    Entails (result s h) inv :=
  outerInduction (target s h) inv (fun i => compose (contextToSource s h inv i) (steps i))

theorem sourceEliminate (s : Specification S N P Q) (h : check s = true) (inv : Assignment S N P)
    {K G m n} (i : Slot P K) {w : World S N G} {args args' : Substitution S K G} {delta c}
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J) [Template.instantiate inv ((source s h).body j)] (inv j))
    (equal : SubstitutionsEqual w args args') (client : Derives n w (substituteFormula args' (inv i) :: delta) c) :
    CutFree w (substituteFormula args (result s h i) :: delta) c :=
  outerEliminate (target s h) inv i (fun j => compose (contextToSource s h inv j) (normalize (steps j))) equal client

theorem sourceApply (s : Specification S N P Q) (h : check s = true) (inv : Assignment S N P)
    {K G l m n} (i : Slot P K) {w : World S N G} {args args' : Substitution S K G} {gamma delta c}
    (producer : Derives l w gamma (substituteFormula args (result s h i)))
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J) [Template.instantiate inv ((source s h).body j)] (inv j))
    (equal : SubstitutionsEqual w args args') (client : Derives n w (substituteFormula args' (inv i) :: delta) c) :
    CutFree w (gamma ++ delta) c := cutAdmissible (normalize producer) (sourceEliminate s h inv i steps equal client)

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
