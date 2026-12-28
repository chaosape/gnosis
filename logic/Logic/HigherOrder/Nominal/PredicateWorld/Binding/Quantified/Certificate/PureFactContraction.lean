import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ClosedValueCuts
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.PureFactCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TwoUse
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.GenericCandidates

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Candidates
variable {P G} {h : History S N P G}

/-- A two-use continuation for one pure fact accepts two independent
    realizers of that fact. The second realizer is inserted inside the
    first cut, matching `Tree.pureContractCut` and the actual reducer. -/
def FactTwoUseTest (f : Equational.Fact S N G)
    {d c} (r : Tree .full h (Formula.fact f :: Formula.fact f :: d) c) : Prop :=
  CheckedTerminating r /\
    forall {g e : Context S N P G} (p : Tree .full h g (Formula.fact f))
      (q : Tree .full h e (Formula.fact f)),
      (factCandidate f).predicate p -> (factCandidate f).predicate q ->
        Terminates (twoUseInteraction p q r)

private theorem factResourceContractSweep
    (f : Equational.Fact S N G) {g d c}
    (evidence : FactTree h.terms [] f)
    (resource : Tree .full h g (.fixed .one))
    (q : Tree .full h (Formula.fact f :: Formula.fact f :: d) c)
    (resourceFree : resource.hasCut = false) (free : q.hasCut = false) :
    (Tree.cut (Tree.factR (m := .full) (h := h) evidence resource)
      (.contractFact f q)).sweep.val =
      ((Tree.factR (m := .full) (h := h) evidence resource).pureContractCut
        q rfl).tree := by
  rw [Tree.sweep]
  have hp : (Tree.factR (m := .full) (h := h) evidence resource).hasCut = false := by
    simp only [Tree.hasCut, resourceFree]
  have hq : (Tree.contractFact f q).hasCut = false := free
  simp only [hp, hq, Bool.false_eq_true, dite_false]
  rfl

private theorem factResourceContractCutTerminates
    (f : Equational.Fact S N G) {g d c}
    (evidence : FactTree h.terms [] f)
    (evidenceAccepted : evidence.check = true)
    (resource : Tree .full h g (.fixed .one))
    (q : Tree .full h (Formula.fact f :: Formula.fact f :: d) c)
    (resourceMember : one.predicate resource)
    (checkedRun : CheckedTerminating q) :
    Terminates (Tree.cut (Tree.factR (m := .full) (h := h) evidence resource)
      (.contractFact f q)) := by
  let closed : Tree .full h [] (Formula.fact f) := .facts evidence
  let .intro resourceFuel resourceDone := (one.membersTerminate resource resourceMember).2
  let resource0 := (resource.reduce resourceFuel).val
  have resource0Member : one.predicate resource0 :=
    (one.reduceMember_iff resource resourceFuel (one.membersTerminate resource resourceMember).1).mpr
      resourceMember
  have resource0Free : resource0.hasCut = false := resourceDone
  let .intro qFuel qDone := checkedRun.2
  let q0 := (q.reduce qFuel).val
  have q0Free : q0.hasCut = false := qDone
  have closedCheck : closed.check = true := evidenceAccepted
  have q0Check : q0.check = true := Tree.reduceAccepted q qFuel checkedRun.1
  have innerCut : Terminates (.cut closed q0) :=
    ClosedValueCuts.cutTerminates closed .evidence evidenceAccepted q0 q0Check
      (terminatesOfCutFree q0 q0Free)
  have innerPlain0 : Terminates (.cut closed (.cut closed q0)) :=
    ClosedValueCuts.cutTerminates closed .evidence evidenceAccepted _
      (Bool.and_eq_true_iff.mpr (.intro closedCheck q0Check)) innerCut
  have innerPlainAccepted : (Tree.cut closed (Tree.cut closed q0)).check = true := by
    simp only [Tree.check, fullMode, Bool.true_and, closedCheck, q0Check]
  have plainRun : CheckedTerminating (Tree.cut closed (Tree.cut closed q0)) :=
    .intro innerPlainAccepted innerPlain0
  have resourceCut := (oneTest (Tree.cut closed (Tree.cut closed q0)) plainRun).2
    resource0 resource0Member
  have pure0 : Terminates
      ((Tree.factR (m := .full) (h := h) evidence resource0).pureContractCut
        q0 rfl).tree := by
    simpa [Tree.pureContractCut, closed, resource0] using resourceCut
  have resourceStep : Next
      ((Tree.factR (m := .full) (h := h) evidence resource0).pureContractCut
        q0 rfl).tree
      (Tree.cut (.factR (m := .full) (h := h) evidence resource0)
        (.contractFact f q0)) := by
    refine .intro rfl ?_
    exact (factResourceContractSweep f evidence resource0 q0 resource0Free q0Free).symm
  have resourceCut0 : Terminates
      (Tree.cut (.factR (m := .full) (h := h) evidence resource0)
        (.contractFact f q0)) :=
    (nextTerminates_iff resourceStep).mp pure0
  have qReduced : Terminates
      (Tree.cut (.factR (m := .full) (h := h) evidence resource0)
        (.contractFact f q)) :=
    (cutReduceRightTerminates_iff
      (.factR (m := .full) (h := h) evidence resource0)
      (.contractFact f q) qFuel
      (terminatesOfCutFree _ resource0Free)).mp (by
        rw [show ((Tree.contractFact f q).reduce qFuel).val = .contractFact f q0 from by
          change ((Tree.contractFact f q).reduce qFuel).val =
            Tree.contractFact f (q.reduce qFuel).val
          exact UnarySweep.reduce (UnarySweep.contractFact f) q qFuel]
        exact resourceCut0)
  have resourceReduced :
      ((Tree.factR (m := .full) (h := h) evidence resource).reduce resourceFuel).val =
        Tree.factR (m := .full) (h := h) evidence resource0 := by
    change ((Tree.factR (m := .full) (h := h) evidence resource).reduce resourceFuel).val =
      Tree.factR (m := .full) (h := h) evidence (resource.reduce resourceFuel).val
    exact UnarySweep.reduce (UnarySweep.factR (h := h) evidence) resource resourceFuel
  exact (cutReduceLeftTerminates_iff
    (.factR (m := .full) (h := h) evidence resource) (.contractFact f q)
    resourceFuel).mp (by simpa [resourceReduced] using qReduced)

/-- Contraction tests every candidate producer against an accepted terminating
    continuation. A resource-backed producer spends its unit resource once;
    only its closed evidence enters the two generated cuts. -/
theorem factContractTestOfTerminating {f : Equational.Fact S N G} {d c}
    (q : Tree .full h (Formula.fact f :: Formula.fact f :: d) c)
    (checkedRun : CheckedTerminating q) :
    Tests (factCandidate f).predicate (.contractFact f q) := by
  have consumer : CheckedTerminating (.contractFact f q) :=
    .intro checkedRun.1 ((UnarySweep.contractFact f).terminates q checkedRun.2)
  apply (testsClose_iff (factSeedTerminates f) (.contractFact f q)).mpr
  refine .intro consumer ?_
  intro g p member
  cases member with
  | facts evidence accepted =>
    exact ClosedValueCuts.cutTerminates (.facts evidence) .evidence accepted _ consumer.1 consumer.2
  | resource evidence resource accepted resourceMember =>
    exact factResourceContractCutTerminates f evidence accepted resource q resourceMember checkedRun

theorem factContractTest {f : Equational.Fact S N G} {d c}
    (q : Tree .full h (Formula.fact f :: Formula.fact f :: d) c)
    (test : FactTwoUseTest f q) :
    Tests (factCandidate f).predicate (.contractFact f q) :=
  factContractTestOfTerminating q test.1

end Candidates
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
