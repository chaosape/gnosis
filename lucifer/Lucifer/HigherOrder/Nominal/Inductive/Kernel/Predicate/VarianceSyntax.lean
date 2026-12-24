import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Syntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

abbrev Directions (P : List (List (Ty S.arity))) := {K : List (Ty S.arity)} -> Slot P K -> Bool


mutual
  /-- Executable polarity check. Each predicate slot has its own requested
      direction; an implication flips that direction only in its domain. -/
  def Template.checkVariance (signs : Directions P) (positive : Bool) {G} (a : Template S N P G) : Bool :=
    match a with
    | .hole i _ => signs i == positive
    | .fixed _ => true
    | .tensor a b | .conj a b | .plus a b => a.checkVariance signs positive && b.checkVariance signs positive
    | .lolli a b => a.checkVariance signs (!positive) && b.checkVariance signs positive
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => a.checkVariance signs positive
    | .mu b _ => b.checkVariance signs positive
  def Definition.checkVariance (signs : Directions P) (positive : Bool) {K G} (a : Definition S N P K G) : Bool :=
    match a with
    | .recur _ => true
    | .fixed a => a.checkVariance signs positive
    | .tensor a b | .conj a b | .plus a b => a.checkVariance signs positive && b.checkVariance signs positive
    | .lolli a b => a.checkVariance signs (!positive) && b.checkVariance signs positive
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => a.checkVariance signs positive
end


end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
