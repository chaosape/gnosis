import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedEvaluation

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction
open Kernel.Predicate (Slot)
open Nested
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

private def singleton {A : Type} {a : A} {X : A -> Type} (x : X a) : {b : A} -> Slot [a] b -> X b :=
  fun i => match i with | .here => x | .there j => nomatch j

/-- Extracting a local binder preserves evaluation at arbitrary supported
    outer and local valuations, including non-represented ones. -/
theorem localEvaluation (M : Scoped.SupportedModel S N) (s : Specification S N P Q) (h : check s = true)
    (rho : ResourceValuation M P) (eta : ResourceValuation M Q) {K} (j : Slot Q K) (env : Environment M.toModel K) :
    Body.evaluate M (fun i e => ((Slots.join rho eta i).toFun e).predicate.toFun) (localTarget s h j) env =
      Kernel.Predicate.Definition.evaluate M rho (fun e => ((eta j).toFun e).predicate.toFun) (s.localBody j) env := by
  rw [localTarget, evaluateBind]
  let one : ResourceValuation M [K] := singleton (X := fun L => (predicateSpace M L).Carrier) (eta j)
  have eq : @Eq ({L : List (Ty S.arity)} -> Slot (P ++ [K]) L -> Environment M.toModel L -> M.resources.pcm.Pred)
      (fun i e => Body.evaluate M (fun k e => ((Slots.join rho eta k).toFun e).predicate.toFun) (injection j i) e)
      (fun i e => ((Slots.join rho one i).toFun e).predicate.toFun) := by
    funext L i
    apply Slots.cases (X := fun i =>
      (fun e => Body.evaluate M (fun k e => ((Slots.join rho eta k).toFun e).predicate.toFun) (injection j i) e) =
      (fun e => ((Slots.join rho one i).toFun e).predicate.toFun)) _ _ i
    . intro J k
      funext e
      simp only [injection, Slots.joinLeft, Body.evaluate, substitutionIdentity]
    . intro J k
      cases k with
      | here =>
        funext e
        simp only [injection, Slots.joinRight]
        change ((Slots.join rho eta (Slots.right P j)).toFun (substituteEnvironment M.toModel (Quantified.identitySubstitution K) e)).predicate.toFun = _
        rw [Slots.joinRight, substitutionIdentity]
        rfl
      | there k => nomatch k
  rw [eq]
  exact NestedRoot.lowerBodyEvaluation M _ _ rho one env

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction
