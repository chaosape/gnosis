import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.ActionFresh

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic
open Inductive.Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)}

/-- The parameter history has ordinary variables followed by predicates and
    contains no fresh declarations. Arbitrary captures can be assigned from it. -/
def parameterTerms : (G : List (Ty S.arity)) -> History S N [] G
  | [] => .empty
  | s :: G => .ordinary s (parameterTerms G)

def parameters (G : List (Ty S.arity)) : (P : List (List (Ty S.arity))) -> History S N P G
  | [] => parameterTerms G
  | K :: P => .predicate K (parameters G P)

def emptyMap {P G} (h : History S N P G) : WorldMap .empty h :=
  match h with
  | .empty => .identity .empty
  | .ordinary s h => .compose (emptyMap h) (.dropOrdinary h s)
  | .predicate K h => .compose (emptyMap h) (.dropPredicate h K)
  | .fresh s allowed h => .compose (emptyMap h) (.dropFresh h s allowed)

def parameterTermMap {P H} (h : History S N P H) : (G : List (Ty S.arity)) -> Substitution S G H -> WorldMap (parameterTerms G) h
  | [], _ => emptyMap h
  | _ :: G, sigma => .assignTerm (sigma .here) (parameterTermMap h G (fun i => sigma (.there i)))

def parameterMap {Q H} (h : History S N Q H) (G : List (Ty S.arity)) (sigma : Substitution S G H) :
    (P : List (List (Ty S.arity))) -> Replacement S N P Q H -> WorldMap (parameters G P) h
  | [], _ => parameterTermMap h G sigma
  | _ :: P, labels => .assignPredicate (labels .here) (parameterMap h G sigma P (fun i => labels (.there i)))

theorem parameterTermMapTerms {P H} (h : History S N P H) (G : List (Ty S.arity)) (sigma : Substitution S G H) :
    @Eq (Substitution S G H) (parameterTermMap h G sigma).terms sigma := by
  induction G with
  | nil => funext s v; cases v
  | cons s G ih =>
    funext t v
    cases v with
    | here => rfl
    | there v => exact congrArg (fun f : Substitution S G H => f v) (ih (fun i => sigma (.there i)))

theorem parameterMapTerms {Q H} (h : History S N Q H) (G : List (Ty S.arity)) (sigma : Substitution S G H)
    (P : List (List (Ty S.arity))) (labels : Replacement S N P Q H) :
    @Eq (Substitution S G H) (parameterMap h G sigma P labels).terms sigma := by
  induction P with
  | nil => exact parameterTermMapTerms h G sigma
  | cons K P ih => exact ih (fun i => labels (.there i))

theorem parameterMapPredicates {Q H} (h : History S N Q H) (G : List (Ty S.arity)) (sigma : Substitution S G H)
    (P : List (List (Ty S.arity))) (labels : Replacement S N P Q H) :
    @Eq (Replacement S N P Q H) (parameterMap h G sigma P labels).predicates labels := by
  induction P with
  | nil => funext K i; cases i
  | cons K P ih =>
    funext J i
    cases i with
    | here => rfl
    | there i => exact congrArg (fun f : Replacement S N P Q H => f i) (ih (fun j => labels (.there j)))

def parameterAction {P Q G H} (h : History S N Q H) (sigma : Substitution S G H) (labels : Replacement S N P Q H) :
    Action (parameters G P) h where
  terms := sigma
  predicates := labels
  represented := .intro (parameterMap h G sigma P labels)
    (.intro (parameterMapTerms h G sigma P labels).symm (parameterMapPredicates h G sigma P labels).symm)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic
