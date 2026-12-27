import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ClosedFixedCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.PureFactCandidates

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Interpretation

private theorem Tree.retype_symm_retype {m P G} {h : History S N P G}
    {g : Context S N P G} {a b : Formula S N P G} (eq : a = b)
    (p : Tree m h g a) : (p.retype rfl eq).retype rfl eq.symm = p := by
  cases eq
  rfl

/-- Every member of the semantic pure-fact candidate belongs to the actual
    closed formula interpretation after the closed assignment cast. This is a
    containment result. It does not identify the semantic and opaque
    candidates or turn an arbitrary opaque member into a semantic member. -/
theorem closed_factCandidateMember {G} (h : History S N [] G)
    (f : Equational.Fact S N G) {g}
    (p : Tree .full h g (Formula.fact f))
    (member : (Candidates.factCandidate f).predicate p) :
    (interpretation (Formula.fact f) (closedAssignment h)).predicate
      (p.retype rfl (closedAssignment_apply h (Formula.fact f)).symm) := by
  let cast := (closedAssignment_apply h (Formula.fact f)).symm
  rw [closed_fact_candidate h f]
  refine (Saturated.retypeMember cast
    (Candidates.cutFreeCandidate h (Formula.fact f))
    (p.retype rfl cast)).mpr ?_
  have back : (p.retype rfl cast).retype rfl cast.symm = p :=
    Tree.retype_symm_retype cast p
  rw [back]
  exact Candidates.factCandidateBelowCutFree f p member

end Interpretation
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
