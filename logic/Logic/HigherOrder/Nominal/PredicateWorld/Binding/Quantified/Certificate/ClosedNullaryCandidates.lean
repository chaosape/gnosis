import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ClosedGenericCandidates

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Interpretation

open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates

/-- Under the closed assignment the interpretation of additive top is the
    saturated terminating candidate. This candidate contains every accepted
    certificate that the actual runner terminates on, in particular `topR`. -/
theorem closedCandidate_top {G} (h : History S N [] G) :
    closedCandidate h (.fixed .top) = Candidates.top (h := h) := by
  unfold closedCandidate
  change Saturated.retype (closedAssignment_apply h (.fixed .top))
      (Candidates.top (h := h)) = Candidates.top
  exact Saturated.retype_proofIrrel _ rfl _

/-- The additive-top right introduction belongs to the actual closed formula
    interpretation at every linear assumption context. -/
theorem closed_topIntro {G} (h : History S N [] G)
    (g : Context S N [] G) :
    (closedCandidate h (.fixed .top)).predicate
      (.topR : Tree .full h g (.fixed .top)) := by
  rw [closedCandidate_top h]
  exact Candidates.topIntro

/-- Under the closed assignment, additive zero is the intersection of all
    saturated candidates. -/
theorem closedCandidate_zero {G} (h : History S N [] G) :
    closedCandidate h (.fixed .zero) = Candidates.zero (h := h) := by
  unfold closedCandidate
  change Saturated.retype (closedAssignment_apply h (.fixed .zero))
      (Candidates.zero (h := h)) = Candidates.zero
  exact Saturated.retype_proofIrrel _ rfl _

/-- The zero-left rule belongs to the actual closed additive-zero candidate. -/
theorem closed_zeroLeftMember {G} (h : History S N [] G)
    (g : Context S N [] G) :
    (closedCandidate h (.fixed .zero)).predicate
      (Tree.zeroL : Tree .full h
        (Formula.fixed .zero :: g) (Formula.fixed .zero)) := by
  rw [closedCandidate_zero h]
  exact Candidates.zeroLeftMember

end Interpretation
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
