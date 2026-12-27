import Logic.HigherOrder.Nominal.Inductive.Positive.Phase.Unrestricted
import Logic.HigherOrder.Nominal.Inductive.Positive.Phase.Interpretation

namespace Logic.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Every signed body preserves structural candidates, without requiring
    representations of its recursive arguments. Fixed leaves retain the old
    interpretation, including their closed nested families. -/
theorem bodyStable {G polarity} (b : Pattern S N P polarity G)
    {x : Valuation S N P} (hx : Stable x) :
    Natural (interpretBody b x) /\ Closed (interpretBody b x) /\ Respectful (interpretBody b x) := by
  match b with
  | .recur i args =>
    exact .intro (reindexNatural args (hx i).left)
      (.intro (reindexClosed args (hx i).right.left) (reindexRespectful args (hx i).right.right))
  | .fixed a =>
    exact .intro (formulaCandidate a).natural
      (.intro (formulaCandidate a).closed (formulaCandidate a).respectful)
  | .tensor a b =>
    exact .intro (closeNatural _) (.intro (closeClosed _)
      (closeRespectful (productRespectful (bodyStable a hx).right.right (bodyStable b hx).right.right)))
  | .lolli a b =>
    exact .intro (closeNatural _) (.intro (closeClosed _)
      (closeRespectful (arrowRespectful (bodyStable a hx).right.right (bodyStable b hx).right.right)))
  | .conj a b =>
    exact .intro (meetNatural (bodyStable a hx).left (bodyStable b hx).left)
      (.intro (meetClosed (bodyStable a hx).right.left (bodyStable b hx).right.left)
        (meetRespectful (bodyStable a hx).right.right (bodyStable b hx).right.right))
  | .plus a b =>
    exact .intro (closeNatural _) (.intro (closeClosed _)
      (closeRespectful (unionRespectful (bodyStable a hx).right.right (bodyStable b hx).right.right)))
  | .bang a =>
    exact .intro (closeNatural _) (.intro (closeClosed _)
      (closeRespectful (reusableRespectful (bodyStable a hx).right.right)))
  | .all _ a =>
    exact .intro (closeNatural _) (.intro (closeClosed _)
      (closeRespectful (everyRespectful (bodyStable a hx).right.right)))
  | .ex _ a =>
    exact .intro (closeNatural _) (.intro (closeClosed _)
      (closeRespectful (someRespectful (bodyStable a hx).right.right)))
  | .nabla _ allowed a =>
    exact .intro (closeNatural _) (.intro (closeClosed _)
      (closeRespectful (blockRespectful allowed (bodyStable a hx).right.right)))
termination_by structural b

theorem familyStable (b : Family S N P) {x : Valuation S N P} (hx : Stable x) :
    Stable (interpretFamily b x) := fun i => bodyStable (b i) hx

/-- This unrestricted fixed-point equation is checked for the actual signed
    family operator, not an operator postulated to satisfy the desired law. -/
theorem unrestrictedFamilyFixed (b : Family S N P) :
    @Eq (Valuation S N P)
      (interpretFamily b (unrestrictedLeast (interpretFamily b)))
      (unrestrictedLeast (interpretFamily b)) := by
  funext K i G w args g
  exact propext (.intro
    (unrestrictedFold _ (interpretFamilyMonotone b) i w args g)
    (unrestrictedUnfold _ (interpretFamilyMonotone b) (fun hx => familyStable b hx) i w args g))

/-- Reflection for a selected old family call. The input is candidate
    membership, not a proof in the predicate-quantified calculus. -/
theorem unrestrictedFamilyReflects (b : Family S N P) {K G} (i : Slot P K)
    (w : World S N G) (args : Substitution S K G) (g : Context S N G)
    (member : unrestrictedLeast (interpretFamily b) i w args g) :
    Positive.CutFree w g (.mu b i args) := by
  have result := unrestrictedReflects b (interpretFamily b) (interpretFamilyMonotone b)
    (fun {_i _x} h {_K} j => bodyCandidate (b j) h) i w args g member
  simpa only [proof, definitionInstance] using result

def constantFamily (v : Assignment S N P) : Family S N P := fun i => .fixed (v i)

/-- Constant families admit the missing identity direction without requiring
    the arbitrary target candidate to have a representing formula. The old
    invariant is the fixed body, not a representation of that target. -/
theorem unrestrictedConstantIdentity (v : Assignment S N P) {K G} (i : Slot P K)
    (w : World S N G) (args : Substitution S K G) :
    unrestrictedLeast (interpretFamily (constantFamily v)) i w args
      [.mu (constantFamily v) i args] := by
  intro x hx pre
  apply (hx i).right.left
  intro H u sigma legal d c test
  have member := pre i u (Logic.HigherOrder.Quantified.composeSubstitution args sigma) _
    ((formulaCandidate (v i)).identity u _)
  have consumer := test.here member
  have result : Positive.CutFree u
      (.mu (constantFamily v) i (Logic.HigherOrder.Quantified.composeSubstitution args sigma) :: d) c :=
    .muL (I := v) (fun _ => .id) (fun _ => .refl _) consumer
  exact result

end Logic.HigherOrder.Nominal.Inductive.Positive.Phase
