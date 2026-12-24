import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent.Append

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep
open Kernel.Predicate (Slot)
open Nested
open Dependent
open Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P Q R : List (List (Ty S.arity))}

abbrev expand {G} (c : Chain S N P Q) (a : Kernel.Predicate.Template S N (P ++ Q) G) := a.bind (replacementOf (templates c))
abbrev expandBody {K G} (c : Chain S N P Q) (b : Kernel.Predicate.Definition S N (P ++ Q) K G) := b.bind (replacementOf (templates c))
abbrev renameBody {K G} (f : Automatic.Renaming (S := S) P Q) (b : Kernel.Predicate.Definition S N P K G) :=
  b.bind (fun i => .hole (f i) (identitySubstitution _))

theorem expandOuter {G} (c : Chain S N P Q) (a : Kernel.Predicate.Template S N P G) :
    expand c (Automatic.rename Automatic.outerInjection a) = a := by
  simp only [expand, Automatic.renameBind]
  have eq : @Eq (Kernel.Predicate.Replacement S N P P)
      (fun i => replacementOf (templates c) (Automatic.outerInjection i)) Kernel.Predicate.identity := by
    funext K i
    simp only [replacementOf, Automatic.outerInjection, Slots.joinLeft]
    rfl
  rw [eq, Kernel.Predicate.Template.bindIdentity]

theorem expandLeft {G} (c : Chain S N P Q) (d : Chain S N P R) (a : Kernel.Predicate.Template S N (P ++ Q) G) :
    expand (append c d) (Automatic.rename Automatic.leftInjection a) = expand c a := by
  simp only [expand, Automatic.renameBind, replacementAppendLeft]

theorem expandRight {G} (c : Chain S N P Q) (d : Chain S N P R) (a : Kernel.Predicate.Template S N (P ++ R) G) :
    expand (append c d) (Automatic.rename Automatic.rightInjection a) = expand d a := by
  simp only [expand, Automatic.renameBind, replacementAppendRight]

theorem renameBodyBind {K G} (f : Automatic.Renaming (S := S) P Q) (b : Kernel.Predicate.Definition S N P K G)
    (theta : Kernel.Predicate.Replacement S N Q R) :
    (renameBody f b).bind theta = b.bind (fun i => theta (f i)) := by
  rw [renameBody, Kernel.Predicate.Definition.bindComposition]
  congr 1
  funext J i
  exact Kernel.Predicate.Template.substituteIdentity (theta (f i))

theorem expandBodyLeft {K G} (c : Chain S N P Q) (d : Chain S N P R) (b : Kernel.Predicate.Definition S N (P ++ Q) K G) :
    expandBody (append c d) (renameBody Automatic.leftInjection b) = expandBody c b := by
  simp only [expandBody, renameBodyBind, replacementAppendLeft]

theorem expandBodyRight {K G} (c : Chain S N P Q) (d : Chain S N P R) (b : Kernel.Predicate.Definition S N (P ++ R) K G) :
    expandBody (append c d) (renameBody Automatic.rightInjection b) = expandBody d b := by
  simp only [expandBody, renameBodyBind, replacementAppendRight]

structure Plan {G} (a : Kernel.Predicate.Template S N P G) where
  signature : List (List (Ty S.arity))
  chain : Chain S N P signature
  context : Kernel.Predicate.Template S N (P ++ signature) G
  checked : accepted context = true
  reconstruct : expand chain context = a

structure BodyPlan {K G} (b : Kernel.Predicate.Definition S N P K G) where
  signature : List (List (Ty S.arity))
  chain : Chain S N P signature
  context : Kernel.Predicate.Definition S N (P ++ signature) K G
  checked : NestedRoot.acceptedBody context = true
  reconstruct : expandBody chain context = b

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep
