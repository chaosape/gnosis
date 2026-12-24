import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Nesting
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.Slots

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
open Inductive.Kernel.Predicate (Slot)
open Inductive.Mutual.Nested
variable {S : Signature} {N : List (Ty S.arity)} {P Q G H K}

def liftBlock (R : List (List (Ty S.arity))) (rho : Renaming P Q) : Renaming (R ++ P) (R ++ Q) :=
  match R with | [] => rho | K :: R => liftRenaming K (liftBlock R rho)

theorem liftBlockCons (R : List (List (Ty S.arity))) (rho : Renaming P Q) (K) :
    @Eq (Renaming ((K :: R) ++ P) ((K :: R) ++ Q)) (liftBlock (K :: R) rho)
      (liftRenaming K (liftBlock R rho)) := by
  rfl

def liftReplacement (R : List (List (Ty S.arity))) (r : Replacement S N P Q G) :
    Replacement S N (R ++ P) (R ++ Q) G :=
  match R with | [] => r | K :: R => Replacement.lift K (liftReplacement R r)

def allPredicates (R : List (List (Ty S.arity))) (a : Formula S N (R ++ P) G) : Formula S N P G :=
  match R with | [] => a | K :: R => allPredicates R (.allPred K a)

def predicateHistory (R : List (List (Ty S.arity))) (h : History S N P G) : History S N (R ++ P) G :=
  match R with | [] => h | K :: R => .predicate K (predicateHistory R h)

def instantiate (values : Replacement S N Q P G) : Replacement S N (Q ++ P) P G :=
  Slots.join values (Replacement.identity P G)

theorem allPredicatesSubstitute (R) (a : Formula S N (R ++ P) G) (sigma : Substitution S G H) :
    (allPredicates R a).substitute sigma = allPredicates R (a.substitute sigma) := by
  induction R with
  | nil => rfl
  | cons K R ih => exact ih (.allPred K a)

theorem allPredicatesRename (R) (a : Formula S N (R ++ P) G) (rho : Renaming P Q) :
    (allPredicates R a).rename rho = allPredicates R (a.rename (liftBlock R rho)) := by
  induction R with
  | nil => rfl
  | cons K R ih => rw [allPredicates, ih, liftBlockCons]; rfl

theorem allPredicatesReplace (R) (a : Formula S N (R ++ P) G) (r : Replacement S N P Q G) :
    (allPredicates R a).replace r = allPredicates R (a.replace (liftReplacement R r)) := by
  induction R with
  | nil => rfl
  | cons K R ih => exact ih (.allPred K a)

theorem allPredicatesRight {mode : Mode} (R) {h : History S N P G} {g : Context S N P G}
    {a : Formula S N (R ++ P) G}
    (p : Derives mode (predicateHistory R h) (g.map (Formula.rename (Slots.right R))) a) :
    Derives mode h g (allPredicates R a) := by
  induction R with
  | nil =>
    have fn : Formula.rename (Slots.right ([] : List (List (Ty S.arity)))) = (id : Formula S N P G -> Formula S N P G) :=
      funext Formula.renameIdentity
    rw [fn, List.map_id] at p
    exact p
  | cons K R ih =>
    apply ih
    apply Derives.allPredR
    simp only [weakenPredicate, List.map_map, Function.comp_def, Formula.renameComposition]
    exact p

theorem allPredicatesLeft (R) {h : History S N P G} (a : Formula S N (R ++ P) G)
    (values : Replacement S N R P G) : CutFree h [allPredicates R a] (a.replace (instantiate values)) := by
  induction R with
  | nil =>
    change CutFree h [a] (a.replace (Replacement.identity P G))
    rw [Formula.replaceIdentity]
    exact .id
  | cons K R ih =>
    have tail := ih (.allPred K a) (fun i => values (.there i))
    have head : CutFree h [(Formula.allPred K a).replace (instantiate (fun i => values (.there i)))]
        (a.replace (instantiate values)) := by
      apply Derives.allPredL (values .here)
      change CutFree h [((a.replace (Replacement.lift K (instantiate (fun i => values (.there i))))).replace
        (Replacement.single (values .here)))] _
      rw [Formula.replaceComposition, Replacement.bindLiftSingle]
      have same : @Eq (Replacement S N ((K :: R) ++ P) P G)
          (Replacement.cons (values .here) (instantiate (fun i => values (.there i)))) (instantiate values) := by
        funext J i
        cases i <;> rfl
      rw [same]
      exact .id
    exact cutAdmissible tail head

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
