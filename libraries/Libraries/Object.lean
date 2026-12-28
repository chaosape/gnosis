import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Family

/-! Object terms for logical API theories.

The canonical object representation is a binary tree.  A unary tree is a
natural number and a binary tree is an ordered pair or a constructor node.
These data have no special kernel status: the SL signature below merely
declares a leaf and a binary constructor, and every equivalence proof is about
ordinary higher-order terms. -/

namespace Gnosis.Libraries

open Logic.HigherOrder

namespace Object

/-- A two-constructor tree used for object encoding. -/
inductive Data where
  | leaf
  | fork (left right : Data)
  deriving DecidableEq, Repr

def signature : Signature where
  arity := fun _ => 0
  parameters := fun _ => 0
  constantType := fun symbol =>
    match symbol with
    | 0 => .base 0
    | 1 => .arrow (.base 0) (.arrow (.base 0) (.base 0))
    | _ => .base 0

abbrev U : Ty signature.arity := .base 0

def leaf {G : List (Ty signature.arity)} : Term signature G U :=
  .const 0 Fin.elim0

def fork {G : List (Ty signature.arity)}
    (left right : Term signature G U) : Term signature G U :=
  .app (.app (.const 1 Fin.elim0) left) right

/-- Quote a raw binary tree into the SL term syntax without reducing or
    identifying any constructor. -/
def quote {G : List (Ty signature.arity)} : Data -> Term signature G U
  | .leaf => leaf
  | .fork left right => fork (quote left) (quote right)

/-- Unary natural-number notation. Zero is a leaf and each successor adds a
    leaf on the left of a binary node. -/
def natCode : Nat -> Data
  | 0 => .leaf
  | n + 1 => .fork .leaf (natCode n)

def natTerm {G : List (Ty signature.arity)}
    (n : Nat) : Term signature G U :=
  quote (natCode n)

/-- Chain links distinguish constructor tags. A tag is never removed by a
    term reduction because the signature has only leaves and application. -/
def tagCode : Nat -> Data
  | 0 => .leaf
  | n + 1 => .fork .leaf (tagCode n)

def taggedCode (tag : Nat) (payload : Data) : Data :=
  .fork (tagCode tag) payload

theorem quote_fork {G : List (Ty signature.arity)} (left right : Data) :
    quote (G := G) (.fork left right) = fork (quote left) (quote right) := rfl

def unarySubstitution {G : List (Ty signature.arity)}
    (value : Term signature G U) : Substitution signature [U] G :=
  fun index =>
    match index with
    | .here => value
    | .there impossible => nomatch impossible

end Object

end Gnosis.Libraries
