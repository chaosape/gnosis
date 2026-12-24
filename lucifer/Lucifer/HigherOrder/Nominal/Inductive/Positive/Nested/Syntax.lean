import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.Slots
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Body

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested
open Mutual.Nested
open Kernel.Predicate (Slot)
open Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)}
variable {P Q : List (List (Ty S.arity))}

/-- Substitute outer parameters while retaining the inner recursive slots.
    Term arguments are substituted by Pattern.bind, including under binders. -/
def capture (i : Assignment S N P) : {K : List (Ty S.arity)} ->
    Slot (P ++ Q) K -> Body S N Q K :=
  Slots.join (fun j => .fixed (i j)) (fun j => .recur j (identitySubstitution _))

def innerFamily (b : Family S N (P ++ Q)) (i : Assignment S N P) : Family S N Q :=
  fun j => (b (Slots.right P j)).bind (capture i)

/-- Inner least fixed points parameterized by the entire outer assignment. -/
def inner (b : Family S N (P ++ Q)) (i : Assignment S N P) : Assignment S N Q :=
  definition (innerFamily b i)

/-- The outer nested fixed point is encoded by the left part of the joint
    family. Bekic's theorem below justifies this encoding syntactically. -/
def outer (b : Family S N (P ++ Q)) : Assignment S N P :=
  fun j => definition b (Slots.left Q j)

def jointInner (b : Family S N (P ++ Q)) : Assignment S N Q :=
  fun j => definition b (Slots.right P j)

theorem joinDefinition (b : Family S N (P ++ Q)) :
    @Eq (Assignment S N (P ++ Q)) (Slots.join (outer b) (jointInner b)) (definition b) :=
  Slots.joinEta (definition b)

theorem fillCapture {K} (a : Body S N (P ++ Q) K) (i : Assignment S N P)
    (j : Assignment S N Q) :
    (a.bind (capture i)).fill j = a.fill (Slots.join i j) := by
  rw [Pattern.fillBind]
  congr 1
  funext K k
  apply Slots.cases (P := P) (Q := Q) (X := fun k => (capture i k).fill j = Slots.join i j k) _ _ k
  . intro K k
    simp only [capture, Slots.joinLeft, Pattern.fill]
  . intro K k
    simp only [capture, Slots.joinRight, Pattern.fill, substituteFormulaIdentity]

theorem innerFill (b : Family S N (P ++ Q)) (i : Assignment S N P)
    (j : Assignment S N Q) {K} (k : Slot Q K) :
    (innerFamily b i k).fill j = (b (Slots.right P k)).fill (Slots.join i j) :=
  fillCapture _ i j

/-- Ordinary term substitution commutes with capture, also under all, ex
    and nabla. Predicate slot scope is independent of term-variable scope. -/
theorem substituteCapture {K L} (a : Body S N (P ++ Q) K) (i : Assignment S N P)
    (sigma : Substitution S K L) :
    (a.bind (capture i)).substitute sigma = (a.substitute sigma).bind (capture i) :=
  a.substituteBind _ sigma

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested
