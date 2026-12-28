import Logic.Reasoning.Specification.Propositional.PermutationWitness

/-! A permutation check with no recursive endpoint arguments.
Compute the endpoints. At each composition compare the two child endpoints
with the stored middle, retaining all comparisons in two aligned trees.
Only the final formula needs equality. -/

namespace Logic.Reasoning.Specification.Propositional.Witness

variable {Item : Type}

def source : Witness Item -> List Item
  | .empty => []
  | .keep a w => a :: w.source
  | .swap a b w => a :: b :: w.source
  | .trans _ p _ => p.source

def target : Witness Item -> List Item
  | .empty => []
  | .keep a w => a :: w.target
  | .swap a b w => b :: a :: w.target
  | .trans _ _ q => q.target

inductive Joins (Item : Type) where
  | leaf
  | branch (leftEnd rightStart : List Item) (left right : Joins Item)

def actual : Witness Item -> Joins Item
  | .empty => .leaf
  | .keep _ w | .swap _ _ w => w.actual
  | .trans _ p q => .branch p.target q.source p.actual q.actual

def expected : Witness Item -> Joins Item
  | .empty => .leaf
  | .keep _ w | .swap _ _ w => w.expected
  | .trans middle p q => .branch middle middle p.expected q.expected

/-- This is the shape of an R formula over four unary function symbols.
No test for decidable equality is needed to state it. -/
def Matches (w : Witness Item) (xs ys : List Item) : Prop :=
  w.source = xs /\ w.target = ys /\ w.actual = w.expected

theorem matches_trans (mid : List Item) (p q : Witness Item) (xs ys : List Item) :
    (trans mid p q).Matches xs ys <-> p.Matches xs mid /\ q.Matches mid ys := by
  simp only [Matches, source, target, actual, expected, Joins.branch.injEq]
  simp only [and_assoc, and_left_comm, and_comm]

/-- Pointwise agreement for the same evidence, even if an invalid
intermediate context is buried underneath valid outer steps. -/
theorem check_iff_matches [DecidableEq Item] (w : Witness Item) (xs ys : List Item) :
    w.check xs ys = true <-> w.Matches xs ys := by
  induction w generalizing xs ys with
  | empty =>
    cases xs <;> cases ys <;> simp [check, Matches, source, target, actual, expected]
  | keep a w ih =>
    match xs, ys with
    | [], _ | _ :: _, [] => simp [check, Matches, source, target]
    | _ :: _, _ :: _ =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, ih]
      simp [Matches, source, target, actual, expected, eq_comm, and_assoc,
        and_left_comm, and_comm]
  | swap a b w ih =>
    match xs, ys with
    | [], _ | [_], _ | _ :: _ :: _, [] | _ :: _ :: _, [_] =>
      simp [check, Matches, source, target]
    | _ :: _ :: _, _ :: _ :: _ =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, ih]
      simp [Matches, source, target, actual, expected, eq_comm, and_assoc,
        and_left_comm, and_comm]
  | trans mid p q ih jh =>
    rw [matches_trans, check, Bool.and_eq_true, ih, jh]

theorem perm_iff_exists_matches [DecidableEq Item] (xs ys : List Item) :
    xs.Perm ys <-> exists w : Witness Item, w.Matches xs ys := by
  rw [perm_iff_exists_check]
  exact exists_congr fun w => check_iff_matches w xs ys

end Logic.Reasoning.Specification.Propositional.Witness
