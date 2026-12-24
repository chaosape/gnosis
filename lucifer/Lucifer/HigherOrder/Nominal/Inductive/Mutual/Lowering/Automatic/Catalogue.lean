import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic.Renaming

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
open Kernel.Predicate (Slot)
open Nested
open Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P Q R : List (List (Ty S.arity))}

/-- Typed local declarations with checked bodies. Runtime code stores the
    declarations; the acceptance witnesses are erased by Lean compilation. -/
structure Catalogue (S : Signature) (N : List (Ty S.arity)) (P Q : List (List (Ty S.arity))) where
  body : {K : List (Ty S.arity)} -> Slot Q K -> Kernel.Predicate.Definition S N P K K
  checked : forall {K} (i : Slot Q K), NestedRoot.acceptedBody (body i) = true

def Catalogue.empty : Catalogue S N P [] where
  body := fun i => nomatch i
  checked := fun i => nomatch i

def Catalogue.single {K} (b : Kernel.Predicate.Definition S N P K K) (h : NestedRoot.acceptedBody b = true) : Catalogue S N P [K] where
  body := fun i => match i with | .here => b | .there j => nomatch j
  checked := by intro J i; cases i with
    | here => exact h
    | there j => nomatch j

def Catalogue.append (a : Catalogue S N P Q) (b : Catalogue S N P R) : Catalogue S N P (Q ++ R) where
  body := Slots.join a.body b.body
  checked := by
    apply Slots.cases
    . intro K i
      simpa only [Slots.joinLeft] using a.checked i
    . intro K i
      simpa only [Slots.joinRight] using b.checked i

def Catalogue.replacement (a : Catalogue S N P Q) : Kernel.Predicate.Replacement S N (P ++ Q) P :=
  Slots.join (fun i => .hole i (identitySubstitution _)) (fun j => .mu (a.body j) (identitySubstitution _))

abbrev expand {G} (a : Catalogue S N P Q) (c : Kernel.Predicate.Template S N (P ++ Q) G) : Kernel.Predicate.Template S N P G :=
  c.bind a.replacement

theorem expandOuter {G} (a : Catalogue S N P Q) (c : Kernel.Predicate.Template S N P G) :
    expand a (rename outerInjection c) = c := by
  simp only [expand, renameBind]
  have eq : @Eq (Kernel.Predicate.Replacement S N P P)
      (fun i => a.replacement (outerInjection i)) Kernel.Predicate.identity := by
    funext K i
    simp only [outerInjection, Catalogue.replacement, Slots.joinLeft]
    rfl
  rw [eq, Kernel.Predicate.Template.bindIdentity]

theorem expandLeft {G} (a : Catalogue S N P Q) (b : Catalogue S N P R) (c : Kernel.Predicate.Template S N (P ++ Q) G) :
    expand (a.append b) (rename leftInjection c) = expand a c := by
  simp only [expand, renameBind]
  congr 1
  funext K i
  apply Slots.cases (X := fun i => (a.append b).replacement (leftInjection i) = a.replacement i) _ _ i
  . intro J j
    simp only [leftInjection, Catalogue.replacement, Slots.joinLeft]
  . intro J j
    simp only [leftInjection, Catalogue.replacement, Slots.joinRight, Catalogue.append, Slots.joinLeft]

theorem expandRight {G} (a : Catalogue S N P Q) (b : Catalogue S N P R) (c : Kernel.Predicate.Template S N (P ++ R) G) :
    expand (a.append b) (rename rightInjection c) = expand b c := by
  simp only [expand, renameBind]
  congr 1
  funext K i
  apply Slots.cases (X := fun i => (a.append b).replacement (rightInjection i) = b.replacement i) _ _ i
  . intro J j
    simp only [rightInjection, Catalogue.replacement, Slots.joinLeft]
  . intro J j
    simp only [rightInjection, Catalogue.replacement, Slots.joinRight, Catalogue.append]

/-- A successful tree translation carries literal source reconstruction.
    No semantic validity or object derivation is assumed by this structure. -/
structure Lifted {G} (a : Kernel.Predicate.Template S N P G) where
  signature : List (List (Ty S.arity))
  catalogue : Catalogue S N P signature
  context : Kernel.Predicate.Template S N (P ++ signature) G
  checked : accepted context = true
  reconstruct : expand catalogue context = a

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
