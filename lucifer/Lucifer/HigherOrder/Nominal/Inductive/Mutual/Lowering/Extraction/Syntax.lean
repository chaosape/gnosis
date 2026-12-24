import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedBody
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Family
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.VarianceBinding

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction
open Kernel.Predicate (Slot)
open Nested
open Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

/-- Outer equations with typed references to a finite group of local binders.
    A local binder captures P and has its own recursive identity. -/
structure Specification (S : Signature) (N : List (Ty S.arity))
    (P Q : List (List (Ty S.arity))) where
  context : {K : List (Ty S.arity)} -> Slot P K -> Kernel.Predicate.Template S N (P ++ Q) K
  localBody : {K : List (Ty S.arity)} -> Slot Q K -> Kernel.Predicate.Definition S N P K K

def check (s : Specification S N P Q) : Bool :=
  allSlots (fun i => accepted (s.context i)) && allSlots (fun j => NestedRoot.acceptedBody (s.localBody j))

theorem contextAccepted (s : Specification S N P Q) (h : check s = true) {K} (i : Slot P K) :
    accepted (s.context i) = true := (allSlotsTrue _).mp (Bool.and_eq_true_iff.mp h).1 i

theorem localAccepted (s : Specification S N P Q) (h : check s = true) {K} (i : Slot Q K) :
    NestedRoot.acceptedBody (s.localBody i) = true := (allSlotsTrue _).mp (Bool.and_eq_true_iff.mp h).2 i

private def singleton {A : Type} {a : A} {X : A -> Type} (x : X a) : {b : A} -> Slot [a] b -> X b :=
  fun i => match i with | .here => x | .there j => nomatch j

/-- The source equation substitutes each local reference by its actual binder. -/
def replacement (s : Specification S N P Q) : Kernel.Predicate.Replacement S N (P ++ Q) P :=
  Slots.join (fun i => .hole i (identitySubstitution _)) (fun j => .mu (s.localBody j) (identitySubstitution _))

def source (s : Specification S N P Q) (h : check s = true) : Kernel.Predicate.Family.System S N P where
  body := fun i => (s.context i).bind (replacement s)
  positive := by
    intro K i
    apply Kernel.Predicate.Template.varianceBind _ _ (fun _ => true) (fun _ => true) true _
      (acceptedPositive _ (contextAccepted s h i))
    apply Slots.cases
    . intro J j
      simp only [replacement, Slots.joinLeft]
      rfl
    . intro J j
      simp only [replacement, Slots.joinRight]
      exact NestedRoot.acceptedBodyPositive _ (localAccepted s h j)

/-- Reindex one local recursive identity into its own global coordinate.
    The other local coordinates cannot appear in this body. -/
def injection {K} (j : Slot Q K) : {J : List (Ty S.arity)} -> Slot (P ++ [K]) J -> Body S N (P ++ Q) J :=
  Slots.join (fun i => .recur (Slots.left Q i) (identitySubstitution _))
    (singleton (X := fun J => Body S N (P ++ Q) J) (.recur (Slots.right P j) (identitySubstitution K)))

def localTarget (s : Specification S N P Q) (h : check s = true) {K} (j : Slot Q K) : Body S N (P ++ Q) K :=
  (NestedRoot.lowerBody (s.localBody j) (localAccepted s h j)).bind (injection j)

def joint (s : Specification S N P Q) (h : check s = true) : Family S N (P ++ Q) :=
  Slots.join (fun i => lower (s.context i) (contextAccepted s h i)) (fun j => localTarget s h j)

def result (s : Specification S N P Q) (h : check s = true) : Assignment S N P := outer (joint s h)

def compile (s : Specification S N P Q) : Option (Assignment S N P) :=
  if h : check s = true then some (result s h) else none

theorem compileSome (s : Specification S N P Q) (a : Assignment S N P) :
    compile s = some (@a) <-> exists h : check s = true, @Eq (Assignment S N P) (result s h) a := by
  unfold compile
  split <;> simp_all

theorem compileNone (s : Specification S N P Q) : compile s = none <-> check s = false := by
  unfold compile
  split <;> simp_all

/-- The actual local formulas used by source induction, at an outer invariant. -/
def locals (s : Specification S N P Q) (rho : Assignment S N P) : Assignment S N Q :=
  fun j => Template.instantiate rho (.mu (s.localBody j) (identitySubstitution _))

theorem sourceFill (s : Specification S N P Q) (h : check s = true) (rho : Assignment S N P) {K} (i : Slot P K) :
    Template.instantiate rho ((source s h).body i) = Template.instantiate (Slots.join rho (locals s rho)) (s.context i) := by
  rw [source, Template.instantiateBind]
  congr 1
  funext J j
  apply Slots.cases (X := fun j => Template.instantiate rho (replacement s j) = Slots.join rho (locals s rho) j) _ _ j
  . intro L k
    simp only [replacement, Slots.joinLeft, Template.instantiate, substituteFormulaIdentity]
  . intro L k
    simp only [replacement, Slots.joinRight, locals]

theorem localFill (s : Specification S N P Q) (h : check s = true) (rho : Assignment S N P)
    (eta : Assignment S N Q) {K} (j : Slot Q K) :
    (localTarget s h j).fill (Slots.join rho eta) =
      (Template.instantiateBody rho (s.localBody j)).fill (Single.singleAssignment (eta j)) := by
  rw [localTarget, Body.fillBind]
  have eq : @Eq (Assignment S N (P ++ [K]))
      (fun i => (injection j i).fill (Slots.join rho eta)) (Slots.join rho (Single.singleAssignment (eta j))) := by
    funext J i
    apply Slots.cases (X := fun i => (injection j i).fill (Slots.join rho eta) =
      Slots.join rho (Single.singleAssignment (eta j)) i) _ _ i
    . intro L k
      simp only [injection, Slots.joinLeft, Body.fill, substituteFormulaIdentity]
    . intro L k
      cases k with
      | here => simp only [injection, Slots.joinRight, singleton, Body.fill, substituteFormulaIdentity]; rfl
      | there k => nomatch k
  rw [eq]
  exact NestedRoot.lowerBodyFill _ _ rho (Single.singleAssignment (eta j))

theorem innerFill (s : Specification S N P Q) (h : check s = true) (rho : Assignment S N P)
    (eta : Assignment S N Q) {K} (j : Slot Q K) :
    (innerFamily (joint s h) rho j).fill eta =
      (Template.instantiateBody rho (s.localBody j)).fill (Single.singleAssignment (eta j)) := by
  rw [Nested.innerFill, joint, Slots.joinRight, localFill]

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction
