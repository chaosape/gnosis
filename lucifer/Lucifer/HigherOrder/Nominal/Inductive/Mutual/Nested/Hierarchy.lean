import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.Syntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested
open Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)}

/-- A finite hierarchy of simultaneous blocks, from outermost to innermost.
    Every body may refer positively to every coordinate. Concatenation keeps
    predicate identities distinct even when their arities coincide. -/
inductive Hierarchy {A : Type} : List A -> Type where
  | nil : Hierarchy []
  | block (P : List A) {Q : List A} (tail : Hierarchy Q) : Hierarchy (P ++ Q)

/-- Compile a hierarchy to actual formulas of the checked simultaneous
    calculus. Each inner block captures all outer formulas selected so far. -/
def solve : {P : List (List (Ty S.arity))} -> Hierarchy P -> Family S N P -> Assignment S N P
  | _, .nil, _ => fun j => nomatch j
  | _, .block _ tail, b => Slots.join (outer b) (solve tail (innerFamily b (outer b)))

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested
