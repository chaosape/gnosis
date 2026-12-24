import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.Application
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template.Variance

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction
open Kernel.Predicate (Slot)
open Nested
open Equational
open Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

theorem localFold (s : Specification S N P Q) (rho : Assignment S N P) {K} (j : Slot Q K) :
    CutFree (parameterWorld K)
      [(Template.instantiateBody rho (s.localBody j)).fill (Single.singleAssignment (locals s rho j))] (locals s rho j) :=
  by
    change CutFree (parameterWorld K)
      [(Template.instantiateBody rho (s.localBody j)).fill (Single.singleAssignment
        (definition (Single.singleFamily (Template.instantiateBody rho (s.localBody j))) .here))] _
    rw [Single.singleDefinition]
    exact foldFormal (Single.singleFamily (Template.instantiateBody rho (s.localBody j))) .here

/-- The extracted inner group has the same formulas as the independent source
    local binders. All coordinates are checked, including repeated arities. -/
theorem innerToLocals (s : Specification S N P Q) (h : check s = true) (rho : Assignment S N P) :
    Entails (inner (joint s h) rho) (locals s rho) := by
  have steps : forall {K} (j : Slot Q K), CutFree (parameterWorld K)
      [(innerFamily (joint s h) rho j).fill (locals s rho)] (locals s rho j) := by
    intro K j
    rw [innerFill]
    exact localFold s rho j
  intro K j
  simpa only [substituteFormulaIdentity, inner, definition] using
    Mutual.induction (innerFamily (joint s h) rho) j (parameterWorld K) (identitySubstitution K) steps

theorem localsToInner (s : Specification S N P Q) (h : check s = true) (rho : Assignment S N P) :
    Entails (locals s rho) (inner (joint s h) rho) := by
  intro K j
  have step : CutFree (parameterWorld K)
      [(Template.instantiateBody rho (s.localBody j)).fill (Single.singleAssignment (inner (joint s h) rho j))]
      (inner (joint s h) rho j) := by
    have p := Nested.innerFold (joint s h) rho j
    rw [joint, Slots.joinRight, localFill] at p
    exact p
  have steps : forall {J} (i : Slot [K] J), CutFree (parameterWorld J)
      [(Single.singleFamily (Template.instantiateBody rho (s.localBody j)) i).fill
        (Single.singleAssignment (inner (joint s h) rho j))]
      (Single.singleAssignment (inner (joint s h) rho j) i) := by
    intro J i
    cases i with
    | here => exact step
    | there i => nomatch i
  have head : Single.singleAssignment (inner (joint s h) rho j) .here = inner (joint s h) rho j := rfl
  simpa only [substituteFormulaIdentity, head, locals, Template.instantiate] using
    Mutual.induction (Single.singleFamily (Template.instantiateBody rho (s.localBody j))) .here
      (parameterWorld K) (identitySubstitution K) steps

theorem contextToSource (s : Specification S N P Q) (h : check s = true) (rho : Assignment S N P) {K} (i : Slot P K) :
    CutFree (parameterWorld K) [((joint s h) (Slots.left Q i)).fill (Slots.join rho (inner (joint s h) rho))]
      (Template.instantiate rho ((source s h).body i)) := by
  rw [joint, Slots.joinLeft, lowerFill, sourceFill]
  exact Template.positiveMap _ (acceptedPositive _ (contextAccepted s h i))
    (joinEntails (entailsRefl rho) (innerToLocals s h rho)) _

theorem sourceToContext (s : Specification S N P Q) (h : check s = true) (rho : Assignment S N P) {K} (i : Slot P K) :
    CutFree (parameterWorld K) [Template.instantiate rho ((source s h).body i)]
      (((joint s h) (Slots.left Q i)).fill (Slots.join rho (inner (joint s h) rho))) := by
  rw [joint, Slots.joinLeft, lowerFill, sourceFill]
  exact Template.positiveMap _ (acceptedPositive _ (contextAccepted s h i))
    (joinEntails (entailsRefl rho) (localsToInner s h rho)) _

theorem sourceFold (s : Specification S N P Q) (h : check s = true) {K} (i : Slot P K) :
    CutFree (parameterWorld K) [Template.instantiate (result s h) ((source s h).body i)] (result s h i) :=
  compose (sourceToContext s h (result s h) i) (outerFold (joint s h) i)

theorem sourceUnfold (s : Specification S N P Q) (h : check s = true) {K} (i : Slot P K) :
    CutFree (parameterWorld K) [result s h i] (Template.instantiate (result s h) ((source s h).body i)) :=
  compose (outerUnfold (joint s h) i) (contextToSource s h (result s h) i)

theorem sourceInduction (s : Specification S N P Q) (h : check s = true) (inv : Assignment S N P)
    (steps : forall {K} (i : Slot P K), CutFree (parameterWorld K) [Template.instantiate inv ((source s h).body i)] (inv i)) :
    Entails (result s h) inv :=
  outerInduction (joint s h) inv (fun i => compose (contextToSource s h inv i) (steps i))

/-- Source premises remain in their parameter worlds. The client consumes one
    selected invariant occurrence; all residual multiplicities are retained. -/
theorem sourceEliminate (s : Specification S N P Q) (h : check s = true) (inv : Assignment S N P)
    {K G m n} (i : Slot P K) {w : World S N G} {args args' : Substitution S K G} {delta c}
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J) [Template.instantiate inv ((source s h).body j)] (inv j))
    (equal : SubstitutionsEqual w args args')
    (client : Derives n w (substituteFormula args' (inv i) :: delta) c) :
    CutFree w (substituteFormula args (result s h i) :: delta) c :=
  outerEliminate (joint s h) inv i (fun j => compose (contextToSource s h inv j) (normalize (steps j))) equal client

theorem sourceApply (s : Specification S N P Q) (h : check s = true) (inv : Assignment S N P)
    {K G l m n} (i : Slot P K) {w : World S N G} {args args' : Substitution S K G} {gamma delta c}
    (producer : Derives l w gamma (substituteFormula args (result s h i)))
    (steps : forall {J} (j : Slot P J), Derives m (parameterWorld J) [Template.instantiate inv ((source s h).body j)] (inv j))
    (equal : SubstitutionsEqual w args args')
    (client : Derives n w (substituteFormula args' (inv i) :: delta) c) : CutFree w (gamma ++ delta) c :=
  cutAdmissible (normalize producer) (sourceEliminate s h inv i steps equal client)

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction
