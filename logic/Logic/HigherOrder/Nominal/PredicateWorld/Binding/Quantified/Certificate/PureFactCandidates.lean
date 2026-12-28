import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ConstructorTermination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FixedCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ReusableTermination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Eliminating an index cast preserves termination of the actual runner. -/
theorem ndrecTerminates_iff {P G} {h : History S N P G} {g d : Context S N P G}
    {c : Formula S N P G} (p : Tree .full h g c) (eq : g = d) :
    Terminates (Eq.ndrec (motive := fun ctx => Tree .full h ctx c) p eq) <->
      Terminates p := by
  cases eq
  rfl

private theorem factsPureCutTerminates {P G} {h : History S N P G} {pre d c f}
    (evidence : FactTree h.terms pre f)
    (q : Tree .full h d c) (finite : Terminates q) :
    Terminates ((Tree.facts (m := .full) (h := h) (fs := pre) evidence).pureCut
      (fs := [f]) (rest := []) (.drop q) Focus.head rfl).tree := by
  simp only [Tree.pureCut, PureConsumer.splice, PureConsumer.build,
    ReductionResult.castContextTree]
  let base : Tree .full h ((pre ++ []).map Formula.fact ++ d) c :=
    (Tree.weakenReusable ((pre ++ []).map Formula.fact)
      (by simpa only [List.append_nil] using factContextReusable pre) q).tree
  let eq : (pre ++ []).map Formula.fact ++ d =
      pre.map Formula.fact ++ d := by
    simp only [List.append_nil]
  refine (@ndrecTerminates_iff S N P G h
    ((pre ++ []).map Formula.fact ++ d) (pre.map Formula.fact ++ d) c base eq).mpr ?_
  exact Tree.weakenReusableTerminates ((pre ++ []).map Formula.fact)
    (by simpa only [List.append_nil] using factContextReusable pre) q finite

private theorem factRPureCutTerminates {P G} {h : History S N P G} {g d c f}
    (evidence : FactTree h.terms [] f)
    (resource : Tree .full h g (.fixed .one))
    (q : Tree .full h d c)
    (resourceMember : Candidates.one.predicate resource)
    (runQ : Candidates.CheckedTerminating q) :
    Terminates ((Tree.factR evidence resource).pureCut
      (fs := [f]) (rest := []) (.drop q) Focus.head rfl).tree := by
  simp only [Tree.pureCut, PureConsumer.splice, PureConsumer.build]
  exact (Candidates.oneTest q runQ).2 resource resourceMember

private theorem factsCutFactLSweep {P G} {h : History S N P G} {pre d c f}
    (evidence : FactTree h.terms pre f)
    (q : Tree .full h d c) (free : q.hasCut = false) :
    (Tree.cut (.facts (m := .full) (h := h) (fs := pre) evidence)
        (.factL f q)).sweep.val =
      ((Tree.facts (m := .full) (h := h) (fs := pre) evidence).pureCut
        (fs := [f]) (rest := []) (.drop q) Focus.head rfl).tree := by
  rw [Tree.sweep]
  have hp : (Tree.facts (m := .full) (h := h) (fs := pre) evidence).hasCut = false := rfl
  have hq : (Tree.factL f q).hasCut = false := free
  simp only [hp, hq, Bool.false_eq_true, dite_false]
  rfl

private theorem factRResourceCutFactLSweep {P G} {h : History S N P G} {g d c f}
    (evidence : FactTree h.terms [] f)
    (resource : Tree .full h g (.fixed .one))
    (q : Tree .full h d c) (freeR : resource.hasCut = false)
    (freeQ : q.hasCut = false) :
    (Tree.cut (Tree.factR evidence resource) (.factL f q)).sweep.val =
      ((Tree.factR evidence resource).pureCut
        (fs := [f]) (rest := []) (.drop q) Focus.head rfl).tree := by
  rw [Tree.sweep]
  have hp : (Tree.factR evidence resource).hasCut = false := freeR
  have hq : (Tree.factL f q).hasCut = false := freeQ
  simp only [hp, hq, Bool.false_eq_true, dite_false]
  rfl

private theorem factsCutFactLTerminates {P G} {h : History S N P G} {pre d c f}
    (evidence : FactTree h.terms pre f)
    (q : Tree .full h d c) (checkedRun : Candidates.CheckedTerminating q) :
    Terminates (Tree.cut (.facts (m := .full) (h := h) (fs := pre) evidence)
      (.factL f q)) := by
  let .intro m done := checkedRun.2
  let p : Tree .full h (pre.map Formula.fact) (.fact f) := .facts evidence
  have finiteP : Terminates p := terminatesOfCutFree p rfl
  have qFree : (q.reduce m).val.hasCut = false := done
  have reduced : Terminates (Tree.cut p (.factL f (q.reduce m).val)) := by
    have step : Next
        (((Tree.facts (m := .full) (h := h) (fs := pre) evidence).pureCut
          (fs := [f]) (rest := []) (.drop (q.reduce m).val) Focus.head rfl).tree)
        (Tree.cut p (.factL f (q.reduce m).val)) := by
      refine .intro rfl ?_
      exact (factsCutFactLSweep evidence (q.reduce m).val qFree).symm
    apply (nextTerminates_iff step).mp
    exact factsPureCutTerminates evidence (q.reduce m).val
      (terminatesOfCutFree _ qFree)
  apply (cutReduceRightTerminates_iff p (.factL f q) m finiteP).mp
  have reducedConsumer : (Tree.reduce m (Tree.factL f q)).val =
      Tree.factL f (Tree.reduce m q).val := UnarySweep.reduce (UnarySweep.factL f) q m
  rw [reducedConsumer]
  exact reduced

private theorem factRResourceCutFactLTerminates {P G} {h : History S N P G} {g d c f}
    (evidence : FactTree h.terms [] f)
    (resource : Tree .full h g (.fixed .one))
    (q : Tree .full h d c)
    (resourceMember : Candidates.one.predicate resource)
    (checkedRun : Candidates.CheckedTerminating q) :
    Terminates (Tree.cut (Tree.factR evidence resource) (.factL f q)) := by
  let .intro resourceFuel resourceDone := (Candidates.one.membersTerminate resource resourceMember).2
  let .intro qFuel qDone := checkedRun.2
  let resource0 := (resource.reduce resourceFuel).val
  let q0 := (q.reduce qFuel).val
  have resource0Member : Candidates.one.predicate resource0 :=
    (Candidates.one.reduceMember_iff resource resourceFuel
      (Candidates.one.membersTerminate resource resourceMember).1).mpr resourceMember
  have resource0Free : resource0.hasCut = false := resourceDone
  have q0Free : q0.hasCut = false := qDone
  have q0Accepted : q0.check = true := Tree.reduceAccepted q qFuel checkedRun.1
  have reduced : Terminates (Tree.cut (Tree.factR evidence resource0) (.factL f q0)) := by
    have step : Next
        (((Tree.factR evidence resource0).pureCut
          (fs := [f]) (rest := []) (.drop q0) Focus.head rfl).tree)
        (Tree.cut (Tree.factR evidence resource0) (.factL f q0)) := by
      refine .intro rfl ?_
      exact (factRResourceCutFactLSweep evidence resource0 q0 resource0Free q0Free).symm
    apply (nextTerminates_iff step).mp
    exact factRPureCutTerminates evidence resource0 q0 resource0Member
      (.intro q0Accepted (terminatesOfCutFree q0 q0Free))
  have reducedProducer : Terminates
      (Tree.cut (Tree.factR evidence resource0) (.factL f q)) := by
    apply (cutReduceRightTerminates_iff (Tree.factR evidence resource0) (.factL f q)
      qFuel (terminatesOfCutFree (Tree.factR evidence resource0) resource0Free)).mp
    have qReduced : (Tree.reduce qFuel (Tree.factL f q)).val = Tree.factL f q0 :=
      UnarySweep.reduce (UnarySweep.factL f) q qFuel
    simpa only [q0, qReduced] using reduced
  have pReduced : (Tree.reduce resourceFuel (Tree.factR evidence resource)).val =
      Tree.factR evidence resource0 :=
    UnarySweep.reduce (UnarySweep.factR (h := h) evidence) resource resourceFuel
  exact (cutReduceLeftTerminates_iff (Tree.factR evidence resource)
    (.factL f q) resourceFuel).mp (by
      simpa only [pReduced, resource0] using reducedProducer)

namespace Candidates
variable {P G} {h : History S N P G}

/-- The pure introduction shapes for a fixed equality or freshness fact. A
    resource-carrying introduction retains its proof of the unit candidate. -/
inductive FactSeed (f : Equational.Fact S N G) :
    {g : Context S N P G} -> Tree .full h g (Formula.fact f) -> Prop where
  | facts (evidence : FactTree h.terms [] f) (accepted : evidence.check = true) :
      FactSeed f (.facts evidence)
  | resource {g : Context S N P G} (evidence : FactTree h.terms [] f)
      (resource : Tree .full h g (.fixed .one)) (accepted : evidence.check = true)
      (resourceMember : one.predicate resource) :
      FactSeed f (.factR evidence resource)

theorem factSeedTerminates (f : Equational.Fact S N G) :
    AllTerminate (FactSeed (h := h) f) := by
  intro g p member
  cases member with
  | facts evidence accepted =>
      exact .intro accepted (terminatesOfCutFree (.facts evidence) rfl)
  | resource evidence resource accepted resourceMember =>
      have resourceRun := one.membersTerminate resource resourceMember
      have acceptedTree : (Tree.factR evidence resource).check = true := by
        exact Bool.and_eq_true_iff.mpr (.intro accepted resourceRun.1)
      exact .intro acceptedTree
        ((UnarySweep.factR (h := h) evidence).terminates resource resourceRun.2)

/-- Saturated semantics for one pure fact. Its seeds are checked evidence and
    resource-carrying evidence supported by the unit candidate. -/
def factCandidate (f : Equational.Fact S N G) : Saturated h (Formula.fact f) :=
  .closure (FactSeed f) (factSeedTerminates f)

/-- Equality of fixed fact formulas transports the semantic fact candidate by
    the same formula cast that retypes its members and consumers. -/
theorem factCandidate_retype {P G} {h : History S N P G}
    {f f' : Equational.Fact S N G} (eq : Formula.fact f = Formula.fact f') :
    Eq.ndrec (motive := fun a => Saturated h a)
      (factCandidate (h := h) (f := f)) eq =
      factCandidate (h := h) (f := f') := by
  have same : f = f' := factInjective eq
  cases same
  cases eq
  rfl

theorem factCandidateEvidenceMember (f : Equational.Fact S N G)
    (evidence : FactTree h.terms [] f) (accepted : evidence.check = true) :
    (factCandidate f).predicate (.facts evidence) :=
  enter (factSeedTerminates f) _ (.facts evidence accepted)

theorem factCandidateResourceMember (f : Equational.Fact S N G)
    {g : Context S N P G}
    (evidence : FactTree h.terms [] f) (resource : Tree .full h g (.fixed .one))
    (accepted : evidence.check = true) (resourceMember : one.predicate resource) :
    (factCandidate f).predicate (.factR evidence resource) :=
  enter (factSeedTerminates f) _ (.resource evidence resource accepted resourceMember)

/-- `factL` is an elimination test of the saturated pure-fact candidate. The
    proof follows the real reducer: reduce the continuation, then evaluate the
    selected seed. It establishes the local elimination rule, not full
    assumption-context adequacy or global termination. -/
theorem factLeftTest {f : Equational.Fact S N G} {d c}
    (q : Tree .full h d c) (checkedRun : CheckedTerminating q) :
    Tests (factCandidate f).predicate (.factL f q) := by
  apply (testsClose_iff (factSeedTerminates f) (.factL f q)).mpr
  refine .intro (.intro checkedRun.1 ((UnarySweep.factL f).terminates q checkedRun.2)) ?_
  intro g p member
  cases member with
  | facts evidence accepted =>
      exact factsCutFactLTerminates evidence q checkedRun
  | resource evidence resource accepted resourceMember =>
      exact factRResourceCutFactLTerminates evidence resource q resourceMember checkedRun

/-- The semantic pure-fact candidate is below the opaque cut-free candidate
    for the same formula. This shows compatibility with the existing fixed
    formula interpretation without claiming equality of the two candidates. -/
theorem factCandidateBelowCutFree (f : Equational.Fact S N G) :
    Included (factCandidate (h := h) f).predicate
      (cutFreeCandidate h (Formula.fact f)).predicate := by
  apply closeLeast (cutFreeCandidate h (Formula.fact f)).closed
  intro g p member
  cases member with
  | facts evidence accepted =>
      exact factEvidenceMember f evidence accepted
  | resource evidence resource accepted resourceMember =>
      exact factResourceMember f evidence resource accepted resourceMember

end Candidates
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
