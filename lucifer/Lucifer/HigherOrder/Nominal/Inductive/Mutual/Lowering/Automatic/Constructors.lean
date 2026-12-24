import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic.Catalogue

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
open Kernel.Predicate (Slot)
open Nested
open Quantified (identitySubstitution)
variable {S : Signature} {N G : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Direct fragments require no local declarations. -/
def Lifted.direct (a : Kernel.Predicate.Template S N P G) (h : accepted a = true) : Lifted a where
  signature := []
  catalogue := Catalogue.empty
  context := rename outerInjection a
  checked := (acceptedRename _ a).trans h
  reconstruct := expandOuter _ a

def Lifted.tensor {a b : Kernel.Predicate.Template S N P G} (x : Lifted a) (y : Lifted b) : Lifted (.tensor a b) where
  signature := x.signature ++ y.signature
  catalogue := x.catalogue.append y.catalogue
  context := .tensor (rename leftInjection x.context) (rename rightInjection y.context)
  checked := by simp only [accepted, acceptedRename, x.checked, y.checked, Bool.and_self]
  reconstruct := by simp only [expand, Kernel.Predicate.Template.bind, expandLeft, expandRight, x.reconstruct, y.reconstruct]

def Lifted.conj {a b : Kernel.Predicate.Template S N P G} (x : Lifted a) (y : Lifted b) : Lifted (.conj a b) where
  signature := x.signature ++ y.signature
  catalogue := x.catalogue.append y.catalogue
  context := .conj (rename leftInjection x.context) (rename rightInjection y.context)
  checked := by simp only [accepted, acceptedRename, x.checked, y.checked, Bool.and_self]
  reconstruct := by simp only [expand, Kernel.Predicate.Template.bind, expandLeft, expandRight, x.reconstruct, y.reconstruct]

def Lifted.plus {a b : Kernel.Predicate.Template S N P G} (x : Lifted a) (y : Lifted b) : Lifted (.plus a b) where
  signature := x.signature ++ y.signature
  catalogue := x.catalogue.append y.catalogue
  context := .plus (rename leftInjection x.context) (rename rightInjection y.context)
  checked := by simp only [accepted, acceptedRename, x.checked, y.checked, Bool.and_self]
  reconstruct := by simp only [expand, Kernel.Predicate.Template.bind, expandLeft, expandRight, x.reconstruct, y.reconstruct]

/-- A closed domain is preserved directly, so no local slot becomes a
    negative recursive occurrence in the extracted context. -/
def Lifted.lolli (a : Kernel.Predicate.Template S N P G) (h : closed a = true)
    {b : Kernel.Predicate.Template S N P G} (y : Lifted b) : Lifted (.lolli a b) where
  signature := y.signature
  catalogue := y.catalogue
  context := .lolli (rename outerInjection a) y.context
  checked := by simp only [accepted, closedRename, h, y.checked, Bool.and_self]
  reconstruct := by simp only [expand, Kernel.Predicate.Template.bind, expandOuter, y.reconstruct]

def Lifted.bang {a : Kernel.Predicate.Template S N P G} (x : Lifted a) : Lifted (.bang a) where
  signature := x.signature
  catalogue := x.catalogue
  context := .bang x.context
  checked := x.checked
  reconstruct := congrArg Kernel.Predicate.Template.bang x.reconstruct

def Lifted.all (s : Ty S.arity) {a : Kernel.Predicate.Template S N P (s :: G)} (x : Lifted a) : Lifted (.all s a) where
  signature := x.signature
  catalogue := x.catalogue
  context := .all s x.context
  checked := x.checked
  reconstruct := congrArg (Kernel.Predicate.Template.all s) x.reconstruct

def Lifted.ex (s : Ty S.arity) {a : Kernel.Predicate.Template S N P (s :: G)} (x : Lifted a) : Lifted (.ex s a) where
  signature := x.signature
  catalogue := x.catalogue
  context := .ex s x.context
  checked := x.checked
  reconstruct := congrArg (Kernel.Predicate.Template.ex s) x.reconstruct

def Lifted.nabla (s : Ty S.arity) (allowed : List.Mem s N)
    {a : Kernel.Predicate.Template S N P (s :: G)} (x : Lifted a) : Lifted (.nabla s allowed a) where
  signature := x.signature
  catalogue := x.catalogue
  context := .nabla s allowed x.context
  checked := x.checked
  reconstruct := congrArg (Kernel.Predicate.Template.nabla s allowed) x.reconstruct

/-- One encountered local binder becomes one distinct typed declaration.
    Its formal arguments are preserved at the replacement occurrence. -/
def Lifted.mu {K} (b : Kernel.Predicate.Definition S N P K K) (h : NestedRoot.acceptedBody b = true)
    (args : Substitution S K G) : Lifted (.mu b args) where
  signature := [K]
  catalogue := Catalogue.single b h
  context := .hole (Slots.right P .here) args
  checked := rfl
  reconstruct := by
    simp only [expand, Kernel.Predicate.Template.bind, Catalogue.replacement, Slots.joinRight]
    rfl

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
