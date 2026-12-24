import Lucifer.FirstOrder.Derivation

/-! A constructor language over first-order elements of sort s. The list
    parameter ranges over finite constructor trees independently of the
    ordinary term substitution. -/
namespace Lucifer.FirstOrder.Lists

inductive Expr (G : List Ty) (s : Ty) where
  | param
  | nil
  | cons (head : Term G s) (tail : Expr G s)

def Expr.expand {G H : List Ty} {s : Ty} (sigma : Substitution G H)
    (xs : List (Term H s)) : Expr G s -> List (Term H s)
  | .param => xs
  | .nil => []
  | .cons t ts => substitute sigma t :: ts.expand sigma xs

inductive Assertion (G : List Ty) (s : Ty) where
  | base (A : Formula G)
  | listOf (P : Formula (s :: G)) (ts : Expr G s)
  | tensor (a b : Assertion G s)
  | lolli (a b : Assertion G s)

/-- Unfold the positive list predicate on a known constructor spine. -/
def unfoldList {H : List Ty} (s : Ty) (P : Formula (s :: H)) :
    List (Term H s) -> Formula H
  | [] => .one
  | x :: xs => .tensor (instantiate s x P) (unfoldList s P xs)

def Assertion.expand {G H : List Ty} {s : Ty} (sigma : Substitution G H)
    (xs : List (Term H s)) : Assertion G s -> Formula H
  | .base A => substituteFormula sigma A
  | .listOf P ts => unfoldList s (substituteFormula (liftSubstitution s sigma) P)
      (ts.expand sigma xs)
  | .tensor A B => .tensor (A.expand sigma xs) (B.expand sigma xs)
  | .lolli A B => .lolli (A.expand sigma xs) (B.expand sigma xs)

end Lucifer.FirstOrder.Lists
