import Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.Hierarchy

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested
open Mutual.Nested
open Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Compile a hierarchy to actual formulas of the checked simultaneous
    calculus. Each inner block captures all outer formulas selected so far. -/
def solve : {P : List (List (Ty S.arity))} -> Hierarchy P -> Family S N P -> Assignment S N P
  | _, .nil, _ => fun j => nomatch j
  | _, .block _ tail, b => Slots.join (outer b) (solve tail (innerFamily b (outer b)))

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Nested
