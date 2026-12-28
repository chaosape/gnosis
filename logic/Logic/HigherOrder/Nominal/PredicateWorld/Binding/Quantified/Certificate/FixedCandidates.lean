import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CandidateReduction
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Facts
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.UnitCandidates

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Candidates
variable {P G} {h : History S N P G} {g : Context S N P G}

/-- An accepted tree belongs to the cut-free candidate exactly when the
    actual runner terminates on it. This is the fixed-history form of the
    maximal terminating candidate. It still makes no claim about which
    accepted trees terminate. -/
theorem cutFreeCandidate_member_iff_terminating {a} (p : Tree .full h g a)
    (accepted : p.check = true) :
    (cutFreeCandidate h a).predicate p <-> CheckedTerminating p := by
  constructor
  . intro member
    exact (cutFreeCandidate h a).membersTerminate p member
  . intro checkedRun
    let .intro fuel done := checkedRun.2
    let reduced := (p.reduce fuel).val
    have reducedAccepted : reduced.check = true := p.reduceAccepted fuel accepted
    have seed : cutFree (h := h) (a := a) reduced := .intro reducedAccepted done
    have reducedMember : (cutFreeCandidate h a).predicate reduced :=
      enter cutFreeTerminates reduced seed
    exact ((cutFreeCandidate h a).reduceMember_iff p fuel accepted).mp reducedMember

/-- Freshness and equality conclusions are fixed formulas. Their `facts`
    constructor is a cut-free pure leaf, so it belongs to the fixed-leaf
    candidate without any assumption under which the fact was proved. -/
theorem factEvidenceMember (f : Equational.Fact S N G)
    (evidence : FactTree h.terms [] f) (accepted : evidence.check = true) :
    (cutFreeCandidate h (Formula.fact f)).predicate (.facts evidence) := by
  apply cutFreeMember
  exact accepted
  rfl

/-- A `factR` conclusion belongs to the fixed-leaf candidate once its
    resource proof belongs to the multiplicative-unit candidate. The
    constructor preserves termination in the actual runner. -/
theorem factResourceMember (f : Equational.Fact S N G)
    (evidence : FactTree h.terms [] f)
    (resource : Tree .full h g (.fixed .one))
    (evidenceAccepted : evidence.check = true)
    (resourceMember : Candidates.one.predicate resource) :
    (cutFreeCandidate h (Formula.fact f)).predicate (.factR evidence resource) := by
  have resourceRun := Candidates.one.membersTerminate resource resourceMember
  have accepted : (Tree.factR evidence resource).check = true := by
    simp only [Tree.check, evidenceAccepted, resourceRun.1, Bool.and_self]
  have finite : Terminates (.factR evidence resource) :=
    (UnarySweep.factR (h := h) evidence).terminates resource resourceRun.2
  exact (cutFreeCandidate_member_iff_terminating (.factR evidence resource) accepted).mpr
    (.intro accepted finite)

/-- The two fixed equality/freshness formulas inherit the same constructor
    results through the literal definition of `Formula.fact`. -/
theorem equalEvidenceMember {s} (t u : Term S G s)
    (evidence : FactTree h.terms [] (.equal t u)) (accepted : evidence.check = true) :
    (cutFreeCandidate h (.fixed (.equal t u))).predicate (.facts evidence) :=
  factEvidenceMember (.equal t u) evidence accepted

theorem freshEvidenceMember {s t} {allowed : List.Mem s N}
    (name : Term S G s) (value : Term S G t)
    (evidence : FactTree h.terms [] (.fresh allowed name value))
    (accepted : evidence.check = true) :
    (cutFreeCandidate h (.fixed (.fresh s allowed name value))).predicate
      (.facts evidence) :=
  factEvidenceMember (.fresh allowed name value) evidence accepted

end Candidates
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
