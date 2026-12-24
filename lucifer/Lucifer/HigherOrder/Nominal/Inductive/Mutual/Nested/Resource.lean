import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.SemanticLaws

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.Resource
open Lucifer.Nominal.Sets
open Kernel.Predicate (Slot valuationSpace)
open Kernel.Predicate.Family (Below Monotone least leastFixed leastFold leastInduction belowAntisymm)
variable {S : Signature} {N : List (Ty S.arity)}
variable {P Q : List (List (Ty S.arity))}

/-- Grouping predicate coordinates is equivariant; no fresh names are chosen. -/
def joinMap (M : Scoped.SupportedModel S N) (P Q : List (List (Ty S.arity))) :
    Map ((valuationSpace M P).product (valuationSpace M Q)) (valuationSpace M (P ++ Q)) where
  toFun := fun x => Slots.join x.1 x.2
  finite := .intro [] (functionSupport.mpr (by
    intro p _ x
    funext K k
    apply Slots.cases (X := fun k => Slots.join
      ((valuationSpace M P).action.act p x.1) ((valuationSpace M Q).action.act p x.2) k =
      (predicateSpace M _).action.act p (Slots.join x.1 x.2 k)) _ _ k
    . intro K k
      simp only [Slots.joinLeft]
    . intro K k
      simp only [Slots.joinRight]))

def leftMap (M : Scoped.SupportedModel S N) (P Q : List (List (Ty S.arity))) :
    Map (valuationSpace M (P ++ Q)) (valuationSpace M P) :=
  Slot.tuple (predicateSpace M) (fun i => Slot.project (predicateSpace M) (Slots.left Q i))

def rightMap (M : Scoped.SupportedModel S N) (P Q : List (List (Ty S.arity))) :
    Map (valuationSpace M (P ++ Q)) (valuationSpace M Q) :=
  Slot.tuple (predicateSpace M) (fun i => Slot.project (predicateSpace M) (Slots.right P i))

theorem belowRefl (M : Scoped.SupportedModel S N) (p : ResourceValuation M P) : Below M p p :=
  fun _ _ _ h => h

theorem joinBelow (M : Scoped.SupportedModel S N) {p p' : ResourceValuation M P}
    {q q' : ResourceValuation M Q} (hp : Below M p p') (hq : Below M q q') :
    Below M (Slots.join p q) (Slots.join p' q') := by
  apply Slots.cases
  . intro K k
    simpa only [Slots.joinLeft] using hp k
  . intro K k
    simpa only [Slots.joinRight] using hq k

/-- The inner operator keeps an arbitrary supported outer valuation fixed. -/
def innerOperator (M : Scoped.SupportedModel S N)
    (f : Map (valuationSpace M (P ++ Q)) (valuationSpace M (P ++ Q)))
    (p : ResourceValuation M P) : Map (valuationSpace M Q) (valuationSpace M Q) :=
  (rightMap M P Q).compose (f.compose ((joinMap M P Q).compose
    ((Map.constant _ (@p)).pair (Map.identity _))))

def innerMap (M : Scoped.SupportedModel S N)
    (f : Map (valuationSpace M (P ++ Q)) (valuationSpace M (P ++ Q))) :
    Map (valuationSpace M P) (valuationSpace M Q) :=
  (Kernel.Predicate.Family.leastOperation M Q).compose
    (Map.curry ((rightMap M P Q).compose (f.compose (joinMap M P Q))))

theorem innerMapApply (M : Scoped.SupportedModel S N)
    (f : Map (valuationSpace M (P ++ Q)) (valuationSpace M (P ++ Q)))
    (p : ResourceValuation M P) :
    @Eq (ResourceValuation M Q) ((innerMap M f).toFun p) (least M (innerOperator M f p)) := by
  rfl

def outerOperator (M : Scoped.SupportedModel S N)
    (f : Map (valuationSpace M (P ++ Q)) (valuationSpace M (P ++ Q))) :
    Map (valuationSpace M P) (valuationSpace M P) :=
  (leftMap M P Q).compose (f.compose ((joinMap M P Q).compose
    ((Map.identity _).pair (innerMap M f))))

def nestedLeast (M : Scoped.SupportedModel S N)
    (f : Map (valuationSpace M (P ++ Q)) (valuationSpace M (P ++ Q))) : ResourceValuation M (P ++ Q) :=
  Slots.join (least M (outerOperator M f)) ((innerMap M f).toFun (least M (outerOperator M f)))

theorem innerMonotone (M : Scoped.SupportedModel S N)
    (f : Map (valuationSpace M (P ++ Q)) (valuationSpace M (P ++ Q)))
    (mono : Monotone M f) (p : ResourceValuation M P) : Monotone M (innerOperator M f p) :=
  fun _q _q' h {_K} k => mono _ _ (joinBelow M (belowRefl M p) h) (Slots.right P k)

theorem innerParameterMonotone (M : Scoped.SupportedModel S N)
    (f : Map (valuationSpace M (P ++ Q)) (valuationSpace M (P ++ Q)))
    (mono : Monotone M f) {p p' : ResourceValuation M P} (h : Below M p p') :
    Below M ((innerMap M f).toFun p) ((innerMap M f).toFun p') := by
  rw [innerMapApply, innerMapApply]
  apply Kernel.Predicate.Family.leastMonotone M _ _ (innerMonotone M f mono p')
  intro q K k
  exact mono _ _ (joinBelow M h (belowRefl M q)) (Slots.right P k)

theorem outerMonotone (M : Scoped.SupportedModel S N)
    (f : Map (valuationSpace M (P ++ Q)) (valuationSpace M (P ++ Q)))
    (mono : Monotone M f) : Monotone M (outerOperator M f) :=
  fun _p _p' h {_K} k => mono _ _ (joinBelow M h (innerParameterMonotone M f mono h)) (Slots.left Q k)

theorem nestedFixed (M : Scoped.SupportedModel S N)
    (f : Map (valuationSpace M (P ++ Q)) (valuationSpace M (P ++ Q)))
    (mono : Monotone M f) :
    @Eq (ResourceValuation M (P ++ Q)) (f.toFun (nestedLeast M f)) (nestedLeast M f) := by
  funext K k
  apply Slots.cases (X := fun k => f.toFun (nestedLeast M f) k = nestedLeast M f k) _ _ k
  . intro K k
    have h := congrArg (fun p : ResourceValuation M P => p k)
      (leastFixed M (outerOperator M f) (outerMonotone M f mono))
    simpa only [nestedLeast, Slots.joinLeft, outerOperator, Map.compose, Map.pair, Map.identity, joinMap, leftMap, Slot.tuple, Slot.project, id] using h
  . intro K k
    have h := congrArg (fun p : ResourceValuation M Q => p k)
      (leastFixed M (innerOperator M f (least M (outerOperator M f)))
        (innerMonotone M f mono _))
    simpa only [nestedLeast, Slots.joinRight, innerMapApply, innerOperator, Map.compose, Map.pair, Map.identity, Map.constant, joinMap, rightMap, Slot.tuple, Slot.project, id] using h

/-- The nested pair is below every joint pre-fixed valuation, not only
    valuations denoted by object formulas. -/
theorem nestedInduction (M : Scoped.SupportedModel S N)
    (f : Map (valuationSpace M (P ++ Q)) (valuationSpace M (P ++ Q)))
    (mono : Monotone M f) (p : ResourceValuation M (P ++ Q)) (step : Below M (f.toFun p) p) :
    Below M (nestedLeast M f) p := by
  let l : ResourceValuation M P := fun k => p (Slots.left Q k)
  let r : ResourceValuation M Q := fun k => p (Slots.right P k)
  have eta : @Eq (ResourceValuation M (P ++ Q)) (Slots.join l r) p := Slots.joinEta p
  have innerBelow : Below M ((innerMap M f).toFun l) r := by
    rw [innerMapApply]
    apply leastInduction
    intro K k env t ht
    change (((f.toFun (Slots.join l r) (Slots.right P k)).toFun env).predicate.toFun t) at ht
    rw [eta] at ht
    exact step (Slots.right P k) env t ht
  have outerBelow : Below M (least M (outerOperator M f)) l := by
    apply leastInduction
    intro K k env t ht
    have h := mono _ _ (joinBelow M (belowRefl M l) innerBelow) (Slots.left Q k) env t ht
    rw [eta] at h
    exact step (Slots.left Q k) env t h
  have total : Below M (nestedLeast M f) (Slots.join l r) := joinBelow M outerBelow
    (fun k env t ht => innerBelow k env t (innerParameterMonotone M f mono outerBelow k env t ht))
  rw [eta] at total
  exact @total

/-- Bekic decomposition for arbitrary heterogeneous groups in the supported
    resource lattice. This proof imports neither derivations nor candidates. -/
theorem decomposition (M : Scoped.SupportedModel S N)
    (f : Map (valuationSpace M (P ++ Q)) (valuationSpace M (P ++ Q)))
    (mono : Monotone M f) :
    @Eq (ResourceValuation M (P ++ Q)) (least M f) (nestedLeast M f) := by
  apply belowAntisymm M
  . apply leastInduction
    rw [Kernel.Predicate.Family.PreFixed, nestedFixed M f mono]
    exact fun _ _ _ h => h
  . exact nestedInduction M f mono _ (leastFold M f mono)

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.Resource
