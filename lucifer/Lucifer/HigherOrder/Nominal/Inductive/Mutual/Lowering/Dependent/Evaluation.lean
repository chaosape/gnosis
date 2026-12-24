import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedEvaluation

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
open Kernel.Predicate (Slot)
open Nested
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

theorem tailMap {K} {X : List (Ty S.arity) -> Type}
    (rho : {J : List (Ty S.arity)} -> Slot P J -> X J) (eta : {J : List (Ty S.arity)} -> Slot (K :: Q) J -> X J) :
    @Eq ({J : List (Ty S.arity)} -> Slot (P ++ Q) J -> X J)
      (fun i => Slots.join rho eta (tailInjection i)) (Slots.join rho (fun j => eta (.there j))) := by
  funext J i
  apply Slots.cases (X := fun i => Slots.join rho eta (tailInjection i) = Slots.join rho (fun j => eta (.there j)) i) _ _ i
  . intro L j
    simp only [tailInjection, Slots.joinLeft]
  . intro L j
    simp only [tailInjection, Slots.joinRight]

theorem headMap {K} {X : List (Ty S.arity) -> Type}
    (rho : {J : List (Ty S.arity)} -> Slot P J -> X J) (eta : {J : List (Ty S.arity)} -> Slot (K :: Q) J -> X J) :
    @Eq ({J : List (Ty S.arity)} -> Slot ((P ++ Q) ++ [K]) J -> X J)
      (fun i => Slots.join rho eta (headInjection i))
      (Slots.join (Slots.join rho (fun j => eta (.there j))) (cons (Q := []) (eta .here) (fun j => nomatch j))) := by
  funext J i
  apply Slots.cases (X := fun i => Slots.join rho eta (headInjection i) =
    Slots.join (Slots.join rho (fun j => eta (.there j))) (cons (Q := []) (eta .here) (fun j => nomatch j)) i) _ _ i
  . intro L j
    simp only [headInjection, Slots.joinLeft]
    exact congrFun (congrFun (tailMap rho eta) L) j
  . intro L j
    cases j with
    | here => simp only [headInjection, Slots.joinRight, cons]
    | there j => nomatch j

theorem reindexEvaluation (M : Scoped.SupportedModel S N) {G} (f : Renaming (S := S) P Q)
    (b : Body S N P G) (rho : ResourceValuation M Q) (env : Environment M.toModel G) :
    Body.evaluate M (fun i e => ((rho i).toFun e).predicate.toFun) (reindex f b) env =
      Body.evaluate M (fun i e => ((rho (f i)).toFun e).predicate.toFun) b env := by
  rw [reindex, evaluateBind]
  congr 1
  funext K i e
  simp only [Body.evaluate, substitutionIdentity]

theorem headEvaluation (M : Scoped.SupportedModel S N) {K} (tail : Chain S N P Q)
    (b : Kernel.Predicate.Definition S N (P ++ Q) K K) (h : NestedRoot.acceptedBody b = true)
    (rho : ResourceValuation M P) (eta : ResourceValuation M (K :: Q)) (env : Environment M.toModel K) :
    Body.evaluate M (fun i e => ((Slots.join rho eta i).toFun e).predicate.toFun) (bodies (.cons tail b h) .here) env =
      Kernel.Predicate.Definition.evaluate M (Slots.join rho (fun j => eta (.there j)))
        (fun e => ((eta .here).toFun e).predicate.toFun) b env := by
  change Body.evaluate M _ (reindex headInjection (NestedRoot.lowerBody b h)) env = _
  rw [reindexEvaluation]
  have eq := congrArg (fun v : ResourceValuation M ((P ++ Q) ++ [K]) =>
    Body.evaluate M (fun i e => ((v i).toFun e).predicate.toFun) (NestedRoot.lowerBody b h) env) (headMap rho eta)
  exact eq.trans (NestedRoot.lowerBodyEvaluation M b h (Slots.join rho (fun j => eta (.there j)))
    (cons (X := fun J => (predicateSpace M J).Carrier) (Q := []) (eta .here) (fun j => nomatch j)) env)

theorem tailEvaluation (M : Scoped.SupportedModel S N) {K J} (tail : Chain S N P Q)
    (b : Kernel.Predicate.Definition S N (P ++ Q) K K) (h : NestedRoot.acceptedBody b = true)
    (rho : ResourceValuation M P) (eta : ResourceValuation M (K :: Q)) (i : Slot Q J) (env : Environment M.toModel J) :
    Body.evaluate M (fun j e => ((Slots.join rho eta j).toFun e).predicate.toFun) (bodies (.cons tail b h) (.there i)) env =
      Body.evaluate M (fun j e => ((Slots.join rho (fun k => eta (.there k)) j).toFun e).predicate.toFun) (bodies tail i) env := by
  change Body.evaluate M _ (reindex tailInjection (bodies tail i)) env = _
  rw [reindexEvaluation]
  exact congrArg (fun v : ResourceValuation M (P ++ Q) =>
    Body.evaluate M (fun j e => ((v j).toFun e).predicate.toFun) (bodies tail i) env) (tailMap rho eta)

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
