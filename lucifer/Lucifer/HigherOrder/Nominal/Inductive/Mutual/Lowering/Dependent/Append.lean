import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent.Source
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic.Renaming

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
open Kernel.Predicate (Slot)
open Nested
open Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P Q R : List (List (Ty S.arity))}

theorem acceptedBodyRename {K G} {T} (f : Automatic.Renaming (S := S) P T) (b : Kernel.Predicate.Definition S N P K G) :
    NestedRoot.acceptedBody (b.bind (fun i => .hole (f i) (identitySubstitution _))) = NestedRoot.acceptedBody b := by
  match b with
  | .recur _ => rfl
  | .fixed a => exact Automatic.acceptedRename f a
  | .tensor a b | .conj a b | .plus a b =>
    simp only [Kernel.Predicate.Definition.bind, NestedRoot.acceptedBody, acceptedBodyRename f a, acceptedBodyRename f b]
  | .lolli a b =>
    simp only [Kernel.Predicate.Definition.bind, NestedRoot.acceptedBody, Automatic.closedRename f a, acceptedBodyRename f b]
  | .bang b | .all _ b | .ex _ b | .nabla _ _ b =>
    simp only [Kernel.Predicate.Definition.bind, NestedRoot.acceptedBody, acceptedBodyRename f b]
termination_by structural b

def append : {Q : List (List (Ty S.arity))} -> Chain S N P Q -> Chain S N P R -> Chain S N P (Q ++ R)
  | _, .nil, right => right
  | _, .cons tail b h, right => .cons (append tail right)
      (b.bind (fun i => .hole (Automatic.leftInjection i) (identitySubstitution _))) ((acceptedBodyRename _ b).trans h)

theorem templatesAppendRight (left : Chain S N P Q) (right : Chain S N P R) {K} (i : Slot R K) :
    templates (append left right) (Slots.right Q i) = templates right i := by
  induction left with
  | nil => rfl
  | cons tail b h ih => exact ih

theorem templatesAppendLeft (left : Chain S N P Q) (right : Chain S N P R) {K} (i : Slot Q K) :
    templates (append left right) (Slots.left R i) = templates left i := by
  induction left generalizing K with
  | nil => nomatch i
  | cons tail b h ih =>
    cases i with
    | here =>
      change Kernel.Predicate.Template.mu
        ((b.bind (fun i => .hole (Automatic.leftInjection i) (identitySubstitution _))).bind (replacementOf (templates (append tail right)))) _ = _
      rw [Kernel.Predicate.Definition.bindComposition]
      have eq : @Eq (Kernel.Predicate.Replacement S N _ P)
          (fun i => (Kernel.Predicate.Template.hole (Automatic.leftInjection i) (identitySubstitution _)).bind (replacementOf (templates (append tail right))))
          (replacementOf (templates tail)) := by
        funext J j
        simp only [Kernel.Predicate.Template.bind, Kernel.Predicate.Template.substituteIdentity]
        apply Slots.cases (X := fun j => replacementOf (templates (append tail right)) (Automatic.leftInjection j) = replacementOf (templates tail) j) _ _ j
        . intro L k
          simp only [Automatic.leftInjection, replacementOf, Slots.joinLeft]
        . intro L k
          simpa only [Automatic.leftInjection, replacementOf, Slots.joinRight, Slots.joinLeft] using ih k
      rw [eq]
      rfl
    | there j => exact ih j

theorem replacementAppendLeft (left : Chain S N P Q) (right : Chain S N P R) :
    @Eq (Kernel.Predicate.Replacement S N (P ++ Q) P)
      (fun i => replacementOf (templates (append left right)) (Automatic.leftInjection i))
      (replacementOf (templates left)) := by
  funext K i
  apply Slots.cases (X := fun i => replacementOf (templates (append left right)) (Automatic.leftInjection i) = replacementOf (templates left) i) _ _ i
  . intro J j
    simp only [Automatic.leftInjection, replacementOf, Slots.joinLeft]
  . intro J j
    simpa only [Automatic.leftInjection, replacementOf, Slots.joinRight, Slots.joinLeft] using templatesAppendLeft left right j

theorem replacementAppendRight (left : Chain S N P Q) (right : Chain S N P R) :
    @Eq (Kernel.Predicate.Replacement S N (P ++ R) P)
      (fun i => replacementOf (templates (append left right)) (Automatic.rightInjection i))
      (replacementOf (templates right)) := by
  funext K i
  apply Slots.cases (X := fun i => replacementOf (templates (append left right)) (Automatic.rightInjection i) = replacementOf (templates right) i) _ _ i
  . intro J j
    simp only [Automatic.rightInjection, replacementOf, Slots.joinLeft]
  . intro J j
    simpa only [Automatic.rightInjection, replacementOf, Slots.joinRight] using templatesAppendRight left right j

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
