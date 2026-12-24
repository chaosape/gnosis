namespace Lucifer.HigherOrder

universe u

/-- Constructor arities belong to the signature. Type parameters are bound
    indices; an expression with no parameters is an object-language type. -/
inductive TypeExpr (arity : Nat -> Nat) (parameters : Nat) where
  | param (index : Fin parameters)
  | base (sort : Nat)
  | con (symbol : Nat) (arguments : Fin (arity symbol) -> TypeExpr arity parameters)
  | arrow (domain codomain : TypeExpr arity parameters)

abbrev Ty (arity : Nat -> Nat) := TypeExpr arity 0

namespace TypeExpr

def subst {a n m} (sigma : Fin n -> TypeExpr a m) : TypeExpr a n -> TypeExpr a m
  | .param i => sigma i
  | .base s => .base s
  | .con c args => .con c (fun i => subst sigma (args i))
  | .arrow A B => .arrow (subst sigma A) (subst sigma B)

theorem substIdentity {a n} (A : TypeExpr a n) : subst .param A = A := by
  induction A with
  | param i => rfl
  | base s => rfl
  | con c args ih => exact congrArg (con c) (funext ih)
  | arrow A B ih jh => simp only [subst, ih, jh]

theorem substComposition {a n m l} (A : TypeExpr a n)
    (sigma : Fin n -> TypeExpr a m) (tau : Fin m -> TypeExpr a l) :
    subst tau (subst sigma A) = subst (fun i => subst tau (sigma i)) A := by
  induction A with
  | param i => rfl
  | base s => rfl
  | con c args ih => exact congrArg (con c) (funext ih)
  | arrow A B ih jh => simp only [subst, ih, jh]

/-- Interpretation into any type algebra, also used with types as carriers. -/
def fold {a n} {U : Type u} (parameter : Fin n -> U) (base : Nat -> U)
    (constructor : (c : Nat) -> (Fin (a c) -> U) -> U) (arrow : U -> U -> U) :
    TypeExpr a n -> U
  | .param i => parameter i
  | .base s => base s
  | .con c args => constructor c (fun i => fold parameter base constructor arrow (args i))
  | .arrow A B => arrow (fold parameter base constructor arrow A) (fold parameter base constructor arrow B)

theorem foldSubst {a n m} {U : Type u} (A : TypeExpr a n)
    (sigma : Fin n -> TypeExpr a m) (parameter : Fin m -> U) (base : Nat -> U)
    (constructor : (c : Nat) -> (Fin (a c) -> U) -> U) (arrow : U -> U -> U) :
    fold parameter base constructor arrow (subst sigma A) =
      fold (fun i => fold parameter base constructor arrow (sigma i)) base constructor arrow A := by
  induction A with
  | param i => rfl
  | base s => rfl
  | con c args ih => exact congrArg (constructor c) (funext ih)
  | arrow A B ih jh => simp only [subst, fold, ih, jh]

end TypeExpr

/-- Each constant has an explicitly quantified type scheme. Instantiation is
    part of term syntax, rather than implicit type inference. -/
structure Signature where
  arity : Nat -> Nat
  parameters : Nat -> Nat
  constantType : (c : Nat) -> TypeExpr arity (parameters c)

end Lucifer.HigherOrder
