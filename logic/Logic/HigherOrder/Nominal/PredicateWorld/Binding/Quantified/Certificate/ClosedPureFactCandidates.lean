import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ClosedFixedCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.PureFactCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ClosedGenericCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InterpretationReplacement
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.PureFactContraction

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Interpretation

private theorem Tree.retype_symm_retype {m P G} {h : History S N P G}
    {g : Context S N P G} {a b : Formula S N P G} (eq : a = b)
    (p : Tree m h g a) : (p.retype rfl eq).retype rfl eq.symm = p := by
  cases eq
  rfl

/-- The closed formula interpretation of a fact is exactly the semantic
    pure-fact candidate after the closed assignment cast. -/
theorem closed_factCandidateMember {G} (h : History S N [] G)
    (f : Equational.Fact S N G) {g}
    (p : Tree .full h g (Formula.fact f))
    (member : (Candidates.factCandidate f).predicate p) :
    (interpretation (Formula.fact f) (closedAssignment h)).predicate
      (p.retype rfl (closedAssignment_apply h (Formula.fact f)).symm) := by
  let cast := (closedAssignment_apply h (Formula.fact f)).symm
  rw [closed_fact_candidate h f]
  refine (Saturated.retypeMember cast
    (Candidates.factCandidate (h := h) (f := f))
    (p.retype rfl cast)).mpr ?_
  have back : (p.retype rfl cast).retype rfl cast.symm = p :=
    Tree.retype_symm_retype cast p
  rw [back]
  exact member

theorem closedCandidate_fact {G} (h : History S N [] G)
    (f : Equational.Fact S N G) :
    closedCandidate h (Formula.fact f) =
      Candidates.factCandidate (h := h) (f := f) := by
  unfold closedCandidate
  rw [closed_fact_candidate h f]
  exact Saturated.retype_apply_symm (closedAssignment_apply h (Formula.fact f))
    (Candidates.factCandidate (h := h) (f := f))

/-- Eliminating a closed equality or freshness fact is a test of its actual
    formula interpretation. The semantic fact candidate makes the checked
    local `factL` rule available without a global termination assumption. -/
theorem closed_factLeftTest {G} (h : History S N [] G)
    (f : Equational.Fact S N G) {d c}
    (q : Tree .full h d c) (checkedRun : Candidates.CheckedTerminating q) :
    Candidates.Tests (closedCandidate h (Formula.fact f)).predicate (.factL f q) := by
  rw [closedCandidate_fact h f]
  exact Candidates.factLeftTest (f := f) q checkedRun

theorem closed_factContractTestOfTerminating {G} (h : History S N [] G)
    (f : Equational.Fact S N G) {d c}
    (q : Tree .full h (Formula.fact f :: Formula.fact f :: d) c)
    (checkedRun : Candidates.CheckedTerminating q) :
    Candidates.Tests (closedCandidate h (Formula.fact f)).predicate (.contractFact f q) := by
  rw [closedCandidate_fact h f]
  exact Candidates.factContractTestOfTerminating q checkedRun

theorem closed_factContractTest {G} (h : History S N [] G)
    (f : Equational.Fact S N G) {d c}
    (q : Tree .full h (Formula.fact f :: Formula.fact f :: d) c)
    (test : Candidates.FactTwoUseTest (h := h) f q) :
    Candidates.Tests (closedCandidate h (Formula.fact f)).predicate (.contractFact f q) := by
  rw [closedCandidate_fact h f]
  exact Candidates.factContractTest q test

end Interpretation
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
