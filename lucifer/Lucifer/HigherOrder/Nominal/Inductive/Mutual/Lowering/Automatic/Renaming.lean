import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction.Syntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
open Kernel.Predicate (Slot)
open Nested
open Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P Q R : List (List (Ty S.arity))}

abbrev Renaming (P Q : List (List (Ty S.arity))) := {K : List (Ty S.arity)} -> Slot P K -> Slot Q K

abbrev rename {G} (f : Renaming (S := S) P Q) (a : Kernel.Predicate.Template S N P G) : Kernel.Predicate.Template S N Q G :=
  a.bind (fun i => .hole (f i) (identitySubstitution _))

mutual
  theorem closedRename {G} (f : Renaming (S := S) P Q) (a : Kernel.Predicate.Template S N P G) :
      closed (rename f a) = closed a := by
    match a with
    | .hole _ _ | .fixed _ => rfl
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [rename, Kernel.Predicate.Template.bind, closed, closedRename f a, closedRename f b]
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a =>
      simp only [rename, Kernel.Predicate.Template.bind, closed, closedRename f a]
    | .mu b args => exact bodyClosedRename f b
  theorem bodyClosedRename {K G} (f : Renaming (S := S) P Q) (b : Kernel.Predicate.Definition S N P K G) :
      bodyClosed (b.bind (fun i => .hole (f i) (identitySubstitution _))) = bodyClosed b := by
    match b with
    | .recur _ => rfl
    | .fixed a => exact closedRename f a
    | .tensor a b | .conj a b | .plus a b =>
      simp only [Kernel.Predicate.Definition.bind, bodyClosed, bodyClosedRename f a, bodyClosedRename f b]
    | .lolli a b =>
      simp only [Kernel.Predicate.Definition.bind, bodyClosed, closedRename f a, bodyClosedRename f b]
    | .bang b | .all _ b | .ex _ b | .nabla _ _ b =>
      simp only [Kernel.Predicate.Definition.bind, bodyClosed, bodyClosedRename f b]
end

theorem acceptedRename {G} (f : Renaming (S := S) P Q) (a : Kernel.Predicate.Template S N P G) :
    accepted (rename f a) = accepted a := by
  match a with
  | .hole _ _ | .fixed _ => rfl
  | .tensor a b | .conj a b | .plus a b =>
    simp only [rename, Kernel.Predicate.Template.bind, accepted, acceptedRename f a, acceptedRename f b]
  | .lolli a b => simp only [rename, Kernel.Predicate.Template.bind, accepted, closedRename f a, acceptedRename f b]
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => simp only [rename, Kernel.Predicate.Template.bind, accepted, acceptedRename f a]
  | .mu b args => exact bodyClosedRename f b
termination_by structural a

theorem renameBind {G} (f : Renaming (S := S) P Q) (a : Kernel.Predicate.Template S N P G)
    (theta : Kernel.Predicate.Replacement S N Q R) :
    (rename f a).bind theta = a.bind (fun i => theta (f i)) := by
  rw [rename, Kernel.Predicate.Template.bindComposition]
  congr 1
  funext K i
  exact Kernel.Predicate.Template.substituteIdentity (theta (f i))

/-- Extend an old external slot into a catalogue without capturing it. -/
def outerInjection : Renaming (S := S) P (P ++ Q) := fun i => Slots.left Q i

def leftInjection : Renaming (S := S) (P ++ Q) (P ++ (Q ++ R)) :=
  Slots.join (fun i => Slots.left (Q ++ R) i) (fun j => Slots.right P (Slots.left R j))

def rightInjection : Renaming (S := S) (P ++ R) (P ++ (Q ++ R)) :=
  Slots.join (fun i => Slots.left (Q ++ R) i) (fun j => Slots.right P (Slots.right Q j))

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
