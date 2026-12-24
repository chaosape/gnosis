import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.VarianceBinding
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Family

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
open Kernel.Predicate (Slot)
open Nested
open Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

def replacementOf (a : {K : List (Ty S.arity)} -> Slot Q K -> Kernel.Predicate.Template S N P K) :
    Kernel.Predicate.Replacement S N (P ++ Q) P := Slots.join (fun i => .hole i (identitySubstitution _)) a

/-- Expand local dependencies into genuine nested source syntax. This may
    produce deeper captures than the earlier automatic checker accepts. -/
def templates : {Q : List (List (Ty S.arity))} -> Chain S N P Q ->
    {K : List (Ty S.arity)} -> Slot Q K -> Kernel.Predicate.Template S N P K
  | _, .nil => fun i => nomatch i
  | _, .cons tail b _ => cons (.mu (b.bind (replacementOf (templates tail))) (identitySubstitution _)) (templates tail)

theorem templatesPositive (c : Chain S N P Q) {K} (i : Slot Q K) :
    (templates c i).checkVariance (fun _ => true) true = true := by
  induction c generalizing K with
  | nil => nomatch i
  | cons tail b h ih =>
    cases i with
    | here =>
      apply Kernel.Predicate.Definition.varianceBind _ _ (fun _ => true) (fun _ => true) true _ (NestedRoot.acceptedBodyPositive b h)
      apply Slots.cases
      . intro J j
        simp only [replacementOf, Slots.joinLeft]
        rfl
      . intro J j
        simpa only [replacementOf, Slots.joinRight] using ih j
    | there i => exact ih i

theorem templatesInstantiate (c : Chain S N P Q) (rho : Assignment S N P) {K} (i : Slot Q K) :
    Template.instantiate rho (templates c i) = formulas c rho i := by
  induction c generalizing K with
  | nil => nomatch i
  | cons tail b h ih =>
    cases i with
    | here =>
      change Template.instantiate rho ((Kernel.Predicate.Template.mu b (identitySubstitution _)).bind (replacementOf (templates tail))) = _
      rw [Template.instantiateBind]
      have eq : @Eq (Assignment S N _) (fun j => Template.instantiate rho (replacementOf (templates tail) j))
          (Slots.join rho (formulas tail rho)) := by
        funext J j
        apply Slots.cases (X := fun j => Template.instantiate rho (replacementOf (templates tail) j) = Slots.join rho (formulas tail rho) j) _ _ j
        . intro L k
          simp only [replacementOf, Slots.joinLeft, Template.instantiate, substituteFormulaIdentity]
        . intro L k
          simpa only [replacementOf, Slots.joinRight] using ih k
      rw [eq]
      rfl
    | there i => exact ih i

structure Specification (S : Signature) (N : List (Ty S.arity)) (P Q : List (List (Ty S.arity))) where
  chain : Chain S N P Q
  context : {K : List (Ty S.arity)} -> Slot P K -> Kernel.Predicate.Template S N (P ++ Q) K

def check (s : Specification S N P Q) : Bool := allSlots (fun i => accepted (s.context i))

theorem contextAccepted (s : Specification S N P Q) (h : check s = true) {K} (i : Slot P K) :
    accepted (s.context i) = true := (allSlotsTrue _).mp h i

def source (s : Specification S N P Q) (h : check s = true) : Kernel.Predicate.Family.System S N P where
  body := fun i => (s.context i).bind (replacementOf (templates s.chain))
  positive := by
    intro K i
    apply Kernel.Predicate.Template.varianceBind _ _ (fun _ => true) (fun _ => true) true _ (acceptedPositive _ (contextAccepted s h i))
    apply Slots.cases
    . intro J j
      simp only [replacementOf, Slots.joinLeft]
      rfl
    . intro J j
      simpa only [replacementOf, Slots.joinRight] using templatesPositive s.chain j

def target (s : Specification S N P Q) (h : check s = true) : Family S N (P ++ Q) :=
  Slots.join (fun i => lower (s.context i) (contextAccepted s h i)) (bodies s.chain)

theorem targetInner (s : Specification S N P Q) (h : check s = true) (rho : Assignment S N P) :
    @Eq (Family S N Q) (innerFamily (target s h) rho) (innerFamily (joint s.chain) rho) := by
  funext K i
  simp only [innerFamily, target, joint, Slots.joinRight]

def result (s : Specification S N P Q) (h : check s = true) : Assignment S N P := outer (target s h)

def compile (s : Specification S N P Q) : Option (Assignment S N P) :=
  if h : check s = true then some (result s h) else none

theorem compileSome (s : Specification S N P Q) (a : Assignment S N P) :
    compile s = some (@a) <-> exists h : check s = true, @Eq (Assignment S N P) (result s h) a := by
  unfold compile
  split <;> simp_all

theorem compileNone (s : Specification S N P Q) : compile s = none <-> check s = false := by
  unfold compile
  split <;> simp_all

theorem sourceFill (s : Specification S N P Q) (h : check s = true) (rho : Assignment S N P) {K} (i : Slot P K) :
    Template.instantiate rho ((source s h).body i) = Template.instantiate (Slots.join rho (formulas s.chain rho)) (s.context i) := by
  rw [source, Template.instantiateBind]
  congr 1
  funext J j
  apply Slots.cases (X := fun j => Template.instantiate rho (replacementOf (templates s.chain) j) = Slots.join rho (formulas s.chain rho) j) _ _ j
  . intro L k
    simp only [replacementOf, Slots.joinLeft, Template.instantiate, substituteFormulaIdentity]
  . intro L k
    simpa only [replacementOf, Slots.joinRight] using templatesInstantiate s.chain rho k

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
