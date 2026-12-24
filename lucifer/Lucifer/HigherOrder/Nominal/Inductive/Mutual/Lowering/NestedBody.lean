import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Substitution
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Variance
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.Syntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedRoot
open Kernel.Predicate (Slot)
open Nested
open Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Local recursion is already strictly positive in Definition. External
    recursive slots must pass the direct compiler in fixed subexpressions. -/
def acceptedBody {K G} (b : Kernel.Predicate.Definition S N P K G) : Bool :=
  match b with
  | .recur _ => true
  | .fixed a => accepted a
  | .tensor a b | .conj a b | .plus a b => acceptedBody a && acceptedBody b
  | .lolli a b => closed a && acceptedBody b
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => acceptedBody a

theorem acceptedBodyPositive {K G} (b : Kernel.Predicate.Definition S N P K G) (h : acceptedBody b = true) :
    b.checkVariance (fun _ => true) true = true := by
  match b with
  | .recur _ => rfl
  | .fixed a => exact acceptedPositive a h
  | .tensor a b | .conj a b | .plus a b =>
    exact Bool.and_eq_true_iff.mpr (.intro (acceptedBodyPositive a (Bool.and_eq_true_iff.mp h).1)
      (acceptedBodyPositive b (Bool.and_eq_true_iff.mp h).2))
  | .lolli a b =>
    exact Bool.and_eq_true_iff.mpr (.intro (closedVariance a (Bool.and_eq_true_iff.mp h).1 _ false)
      (acceptedBodyPositive b (Bool.and_eq_true_iff.mp h).2))
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact acceptedBodyPositive a h
termination_by structural b

/-- Insert one fresh predicate slot after the existing signature. This is
    predicate-scope extension; ordinary variables and nominal worlds stay put. -/
def raise {K G} (a : Body S N P G) : Body S N (P ++ [K]) G :=
  a.bind (fun i => .recur (Slots.left [K] i) (identitySubstitution _))

theorem raiseFill {K G} (a : Body S N P G) (rho : Assignment S N P) (innerInv : Assignment S N [K]) :
    (raise a).fill (Slots.join rho innerInv) = a.fill rho := by
  rw [raise, Body.fillBind]
  congr 1
  funext J i
  simp only [Body.fill, Slots.joinLeft, substituteFormulaIdentity]

def lowerBody {K G} (b : Kernel.Predicate.Definition S N P K G) (h : acceptedBody b = true) : Body S N (P ++ [K]) G :=
  match b with
  | .recur args => .recur (Slots.right P .here) args
  | .fixed a => raise (lower a h)
  | .tensor a b => .tensor (lowerBody a (Bool.and_eq_true_iff.mp h).1) (lowerBody b (Bool.and_eq_true_iff.mp h).2)
  | .conj a b => .conj (lowerBody a (Bool.and_eq_true_iff.mp h).1) (lowerBody b (Bool.and_eq_true_iff.mp h).2)
  | .plus a b => .plus (lowerBody a (Bool.and_eq_true_iff.mp h).1) (lowerBody b (Bool.and_eq_true_iff.mp h).2)
  | .lolli a b => .lolli (closedFormula a) (lowerBody b (Bool.and_eq_true_iff.mp h).2)
  | .bang a => .bang (lowerBody a h)
  | .all s a => .all s (lowerBody a h)
  | .ex s a => .ex s (lowerBody a h)
  | .nabla s allowed a => .nabla s allowed (lowerBody a h)

theorem lowerBodyFill {K G} (b : Kernel.Predicate.Definition S N P K G) (h : acceptedBody b = true)
    (rho : Assignment S N P) (innerInv : Assignment S N [K]) :
    (lowerBody b h).fill (Slots.join rho innerInv) = (Template.instantiateBody rho b).fill innerInv := by
  match b with
  | .recur args => simp only [lowerBody, Template.instantiateBody, Body.fill, Slots.joinRight]
  | .fixed a => exact (raiseFill (lower a h) rho innerInv).trans (lowerFill a h rho)
  | .tensor a b | .conj a b | .plus a b =>
    simp only [lowerBody, Template.instantiateBody, Body.fill,
      lowerBodyFill a (Bool.and_eq_true_iff.mp h).1 rho innerInv, lowerBodyFill b (Bool.and_eq_true_iff.mp h).2 rho innerInv]
  | .lolli a b =>
    simp only [lowerBody, Template.instantiateBody, Body.fill, closedFormula,
      closedInstantiate a (Bool.and_eq_true_iff.mp h).1 (fun _ => .zero) rho,
      lowerBodyFill b (Bool.and_eq_true_iff.mp h).2 rho innerInv]
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a =>
    simp only [lowerBody, Template.instantiateBody, Body.fill, lowerBodyFill a h rho innerInv]
termination_by structural b

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedRoot
