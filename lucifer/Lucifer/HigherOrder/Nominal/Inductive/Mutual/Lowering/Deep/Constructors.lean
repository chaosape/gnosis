import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep.Plans

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep
open Kernel.Predicate (Slot)
open Nested
open Automatic (outerInjection leftInjection rightInjection acceptedRename closedRename)
open Quantified (identitySubstitution)
variable {S : Signature} {N G : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Direct fragments require no local declarations. -/
def Plan.direct (a : Kernel.Predicate.Template S N P G) (h : accepted a = true) : Plan a where
  signature := []
  chain := Dependent.Chain.nil
  context := Automatic.rename outerInjection a
  checked := (acceptedRename _ a).trans h
  reconstruct := expandOuter _ a

def Plan.tensor {a b : Kernel.Predicate.Template S N P G} (x : Plan a) (y : Plan b) : Plan (.tensor a b) where
  signature := x.signature ++ y.signature
  chain := Dependent.append x.chain y.chain
  context := .tensor (Automatic.rename leftInjection x.context) (Automatic.rename rightInjection y.context)
  checked := by simp only [accepted, acceptedRename, x.checked, y.checked, Bool.and_self]
  reconstruct := by simp only [expand, Kernel.Predicate.Template.bind, expandLeft, expandRight, x.reconstruct, y.reconstruct]

def Plan.conj {a b : Kernel.Predicate.Template S N P G} (x : Plan a) (y : Plan b) : Plan (.conj a b) where
  signature := x.signature ++ y.signature
  chain := Dependent.append x.chain y.chain
  context := .conj (Automatic.rename leftInjection x.context) (Automatic.rename rightInjection y.context)
  checked := by simp only [accepted, acceptedRename, x.checked, y.checked, Bool.and_self]
  reconstruct := by simp only [expand, Kernel.Predicate.Template.bind, expandLeft, expandRight, x.reconstruct, y.reconstruct]

def Plan.plus {a b : Kernel.Predicate.Template S N P G} (x : Plan a) (y : Plan b) : Plan (.plus a b) where
  signature := x.signature ++ y.signature
  chain := Dependent.append x.chain y.chain
  context := .plus (Automatic.rename leftInjection x.context) (Automatic.rename rightInjection y.context)
  checked := by simp only [accepted, acceptedRename, x.checked, y.checked, Bool.and_self]
  reconstruct := by simp only [expand, Kernel.Predicate.Template.bind, expandLeft, expandRight, x.reconstruct, y.reconstruct]

/-- A closed domain is preserved directly, so no local slot becomes a
    negative recursive occurrence in the extracted context. -/
def Plan.lolli (a : Kernel.Predicate.Template S N P G) (h : closed a = true)
    {b : Kernel.Predicate.Template S N P G} (y : Plan b) : Plan (.lolli a b) where
  signature := y.signature
  chain := y.chain
  context := .lolli (Automatic.rename outerInjection a) y.context
  checked := by simp only [accepted, closedRename, h, y.checked, Bool.and_self]
  reconstruct := by simp only [expand, Kernel.Predicate.Template.bind, expandOuter, y.reconstruct]

def Plan.bang {a : Kernel.Predicate.Template S N P G} (x : Plan a) : Plan (.bang a) where
  signature := x.signature
  chain := x.chain
  context := .bang x.context
  checked := x.checked
  reconstruct := congrArg Kernel.Predicate.Template.bang x.reconstruct

def Plan.all (s : Ty S.arity) {a : Kernel.Predicate.Template S N P (s :: G)} (x : Plan a) : Plan (.all s a) where
  signature := x.signature
  chain := x.chain
  context := .all s x.context
  checked := x.checked
  reconstruct := congrArg (Kernel.Predicate.Template.all s) x.reconstruct

def Plan.ex (s : Ty S.arity) {a : Kernel.Predicate.Template S N P (s :: G)} (x : Plan a) : Plan (.ex s a) where
  signature := x.signature
  chain := x.chain
  context := .ex s x.context
  checked := x.checked
  reconstruct := congrArg (Kernel.Predicate.Template.ex s) x.reconstruct

def Plan.nabla (s : Ty S.arity) (allowed : List.Mem s N)
    {a : Kernel.Predicate.Template S N P (s :: G)} (x : Plan a) : Plan (.nabla s allowed a) where
  signature := x.signature
  chain := x.chain
  context := .nabla s allowed x.context
  checked := x.checked
  reconstruct := congrArg (Kernel.Predicate.Template.nabla s allowed) x.reconstruct

/-- A local binder is declared after every dependency extracted from its body. -/
def Plan.mu {K} {b : Kernel.Predicate.Definition S N P K K} (x : BodyPlan b)
    (args : Substitution S K G) : Plan (.mu b args) where
  signature := K :: x.signature
  chain := .cons x.chain x.context x.checked
  context := .hole (Slots.right P .here) args
  checked := rfl
  reconstruct := by
    simp only [expand, Kernel.Predicate.Template.bind, Dependent.replacementOf, Slots.joinRight,
      Dependent.templates, Dependent.cons, Kernel.Predicate.Template.substitute]
    change Kernel.Predicate.Template.mu (expandBody x.chain x.context) args = _
    rw [x.reconstruct]

def BodyPlan.recur {K} (args : Substitution S K G) : BodyPlan (P := P) (N := N) (.recur args) where
  signature := []
  chain := .nil
  context := .recur args
  checked := rfl
  reconstruct := rfl

def BodyPlan.fixed {K} {a : Kernel.Predicate.Template S N P G} (x : Plan a) : BodyPlan (K := K) (.fixed a) where
  signature := x.signature
  chain := x.chain
  context := .fixed x.context
  checked := x.checked
  reconstruct := congrArg Kernel.Predicate.Definition.fixed x.reconstruct

def BodyPlan.tensor {K} {a b : Kernel.Predicate.Definition S N P K G} (x : BodyPlan a) (y : BodyPlan b) : BodyPlan (.tensor a b) where
  signature := x.signature ++ y.signature
  chain := Dependent.append x.chain y.chain
  context := .tensor (renameBody leftInjection x.context) (renameBody rightInjection y.context)
  checked := by simp only [NestedRoot.acceptedBody, renameBody, Dependent.acceptedBodyRename, x.checked, y.checked, Bool.and_self]
  reconstruct := by simp only [expandBody, Kernel.Predicate.Definition.bind, expandBodyLeft, expandBodyRight, x.reconstruct, y.reconstruct]

def BodyPlan.conj {K} {a b : Kernel.Predicate.Definition S N P K G} (x : BodyPlan a) (y : BodyPlan b) : BodyPlan (.conj a b) where
  signature := x.signature ++ y.signature
  chain := Dependent.append x.chain y.chain
  context := .conj (renameBody leftInjection x.context) (renameBody rightInjection y.context)
  checked := by simp only [NestedRoot.acceptedBody, renameBody, Dependent.acceptedBodyRename, x.checked, y.checked, Bool.and_self]
  reconstruct := by simp only [expandBody, Kernel.Predicate.Definition.bind, expandBodyLeft, expandBodyRight, x.reconstruct, y.reconstruct]

def BodyPlan.plus {K} {a b : Kernel.Predicate.Definition S N P K G} (x : BodyPlan a) (y : BodyPlan b) : BodyPlan (.plus a b) where
  signature := x.signature ++ y.signature
  chain := Dependent.append x.chain y.chain
  context := .plus (renameBody leftInjection x.context) (renameBody rightInjection y.context)
  checked := by simp only [NestedRoot.acceptedBody, renameBody, Dependent.acceptedBodyRename, x.checked, y.checked, Bool.and_self]
  reconstruct := by simp only [expandBody, Kernel.Predicate.Definition.bind, expandBodyLeft, expandBodyRight, x.reconstruct, y.reconstruct]

def BodyPlan.lolli {K} (a : Kernel.Predicate.Template S N P G) (h : closed a = true)
    {b : Kernel.Predicate.Definition S N P K G} (y : BodyPlan b) : BodyPlan (.lolli a b) where
  signature := y.signature
  chain := y.chain
  context := .lolli (Automatic.rename outerInjection a) y.context
  checked := by simp only [NestedRoot.acceptedBody, closedRename, h, y.checked, Bool.and_self]
  reconstruct := by simp only [expandBody, Kernel.Predicate.Definition.bind, expandOuter, y.reconstruct]

def BodyPlan.bang {K} {a : Kernel.Predicate.Definition S N P K G} (x : BodyPlan a) : BodyPlan (.bang a) where
  signature := x.signature
  chain := x.chain
  context := .bang x.context
  checked := x.checked
  reconstruct := congrArg Kernel.Predicate.Definition.bang x.reconstruct

def BodyPlan.all {K} (s : Ty S.arity)
    {a : Kernel.Predicate.Definition S N P K (s :: G)} (x : BodyPlan a) : BodyPlan (.all s a) where
  signature := x.signature
  chain := x.chain
  context := .all s x.context
  checked := x.checked
  reconstruct := congrArg (Kernel.Predicate.Definition.all s) x.reconstruct

def BodyPlan.ex {K} (s : Ty S.arity)
    {a : Kernel.Predicate.Definition S N P K (s :: G)} (x : BodyPlan a) : BodyPlan (.ex s a) where
  signature := x.signature
  chain := x.chain
  context := .ex s x.context
  checked := x.checked
  reconstruct := congrArg (Kernel.Predicate.Definition.ex s) x.reconstruct

def BodyPlan.nabla {K} (s : Ty S.arity) (allowed : List.Mem s N)
    {a : Kernel.Predicate.Definition S N P K (s :: G)} (x : BodyPlan a) : BodyPlan (.nabla s allowed a) where
  signature := x.signature
  chain := x.chain
  context := .nabla s allowed x.context
  checked := x.checked
  reconstruct := congrArg (Kernel.Predicate.Definition.nabla s allowed) x.reconstruct

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep
