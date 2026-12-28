import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InstanceTransport
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.QuantifierInteraction
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.QuantifierCandidates

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Candidates

def Saturated.retypeInstance {P G} {h : History S N P G} {a b : Formula S N P G}
    (eq : a = b)
    (x : Saturated h a) : Saturated h b := by
  cases eq
  exact x

theorem Saturated.retypeInstanceMember {P G} {h : History S N P G}
    {a b : Formula S N P G} (eq : a = b)
    (x : Saturated h a) {g : Context S N P G} (p : Tree .full h g b) :
    (Saturated.retypeInstance eq x).predicate p <->
      x.predicate (p.retype rfl eq.symm) := by
  cases eq
  rfl

theorem Saturated.transportMember_retype {P G Q H} {h : History S N P G}
    {k : History S N Q H} {g : Context S N P G} {d : Context S N Q H}
    {a : Formula S N P G} {b : Formula S N Q H}
    (x : Saturated h a) (m : WorldMap h k)
    (p : Tree .full h g a) (member : x.predicate p)
    (contexts : mapContext m g = d) (formula : m.apply a = b) :
    (Saturated.retypeInstance formula (x.push m)).predicate
      ((p.transport m).tree.retype contexts formula) := by
  cases contexts
  cases formula
  exact x.transportMember m p member

variable {P G} {h : History S N P G}

/-- The candidate at the instantiated formula is the transported eigenbody
    candidate. Keeping this as an explicit candidate separates membership of
    the instance from the operational evaluation of the eigenbody. -/
def universalTermInstance {s} {a : Formula S N P (s :: G)}
    (x : Saturated (.ordinary s h) a) (t : Term S G s) :
    Saturated h (a.instantiateTerm t) :=
  Saturated.retypeInstance (termAssignmentApply h t a)
    (x.push (.assignTerm t (.identity h)))

private theorem assignTermContext {s} (g : Context S N P G)
    (t : Term S G s) :
    mapContext (.assignTerm t (.identity h)) (weakenTerm s g) = g := by
  simp only [mapContext]
  rw [funext (termAssignmentApply h t), termInstanceContext]

private theorem universalTermInstance_transport_agrees {s}
    {a : Formula S N P (s :: G)} {g : Context S N P G}
    (p : Tree .full (.ordinary s h) (weakenTerm s g) a)
    (t : Term S G s) (accepted : p.check = true) :
    ((p.universalTermInstance t).tree.retype rfl
        (termAssignmentApply h t a).symm).Agrees
      ((p.transport (.assignTerm t (.identity h))).tree.retype
        (assignTermContext g t) rfl) := by
  refine .intro ?_ (.intro ?_ ?_)
  rw [Tree.retype_check]
  exact (p.universalTermInstance t).acceptance accepted
  rw [Tree.retype_check]
  exact p.transportAccepted (.assignTerm t (.identity h)) accepted
  rw [Tree.shape_retype, Tree.shape_retype,
    Tree.shape_universalTermInstance p t accepted,
    p.shape_transport (.assignTerm t (.identity h)) accepted]

theorem universalTermInstanceMember {s} {a : Formula S N P (s :: G)}
    {g : Context S N P G} (x : Saturated (.ordinary s h) a)
    (p : Tree .full (.ordinary s h) (weakenTerm s g) a)
    (t : Term S G s) (member : x.predicate p) :
    (universalTermInstance x t).predicate (p.universalTermInstance t).tree := by
  have mapped := x.transportMember_retype (.assignTerm t (.identity h)) p member
    (assignTermContext g t) (termAssignmentApply h t a)
  let formula := termAssignmentApply h t a
  let q := (p.transport (.assignTerm t (.identity h))).tree
  let qInstance := q.retype (assignTermContext g t) formula
  let qBack := qInstance.retype rfl formula.symm
  let qSingle := q.retype (assignTermContext g t) rfl
  have raw := (Saturated.retypeInstanceMember (termAssignmentApply h t a)
    (x.push (.assignTerm t (.identity h))) qInstance).mp mapped
  have qBackAgreesQSingle : qBack.Agrees qSingle := by
    refine .intro ?_ (.intro ?_ ?_)
    rw [Tree.retype_check, Tree.retype_check]
    exact p.transportAccepted (.assignTerm t (.identity h))
      (x.membersTerminate p member).1
    rw [Tree.retype_check]
    exact p.transportAccepted (.assignTerm t (.identity h))
      (x.membersTerminate p member).1
    rw [Tree.shape_retype, Tree.shape_retype, Tree.shape_retype]
  have rawSingle := ((x.push (.assignTerm t (.identity h))).agrees_iff
    qBackAgreesQSingle).mp raw
  change (Saturated.retypeInstance (termAssignmentApply h t a)
    (x.push (.assignTerm t (.identity h)))).predicate
      (p.universalTermInstance t).tree
  rw [Saturated.retypeInstanceMember]
  exact ((x.push (.assignTerm t (.identity h))).agrees_iff
    (universalTermInstance_transport_agrees p t (x.membersTerminate p member).1)).mpr rawSingle

/-- A test of the transported eigenbody candidate is an elimination test for
    the universal-term candidate. The proof follows the executable order and
    uses the checked principal equation only after both premises become cut-free. -/
theorem universalTermTest {s} {a : Formula S N P (s :: G)}
    {d : Context S N P G} {c : Formula S N P G}
    (x : Saturated (.ordinary s h) a)
    (t : Term S G s)
    (q : Tree .full h (a.instantiateTerm t :: d) c)
    (test : Tests (universalTermInstance x t).predicate q) :
    Tests (universal x).predicate (Tree.allL t q) := by
  apply (testsClose_iff (universalSeedTerminates x) (Tree.allL t q)).mpr
  refine .intro (.intro test.1.1 ?_) ?_
  exact (UnarySweep.allL t).terminates q test.1.2
  intro g producer member
  cases member with
  | intro body member =>
    have bodyRun := x.membersTerminate body member
    let .intro n bodyDone := bodyRun.2
    let .intro m consumerDone := test.1.2
    let bodyOne := (body.reduce n).val
    let consumerOne := (q.reduce m).val
    have bodyAccepted := Tree.reduceAccepted body n bodyRun.1
    have consumerAccepted := Tree.reduceAccepted q m test.1.1
    have reducedMember : x.predicate bodyOne :=
      (x.reduceMember_iff body n bodyRun.1).mpr member
    have instanceMember :
        (universalTermInstance x t).predicate (bodyOne.universalTermInstance t).tree :=
      universalTermInstanceMember x bodyOne t reducedMember
    have tested : Terminates
        (.cut (bodyOne.universalTermInstance t).tree q) :=
      test.2 (bodyOne.universalTermInstance t).tree instanceMember
    have instanceFree : (bodyOne.universalTermInstance t).tree.hasCut = false := by
      change (bodyOne.universalTermInstance t).tree.hasCut = false
      rw [(bodyOne.universalTermInstance t).cutEq]
      exact bodyDone
    have instanceFinite : Terminates (bodyOne.universalTermInstance t).tree :=
      terminatesOfCutFree _ instanceFree
    have testedReduced : Terminates
        (.cut (bodyOne.universalTermInstance t).tree consumerOne) :=
      (cutReduceRightTerminates_iff (bodyOne.universalTermInstance t).tree
        q m instanceFinite).mpr tested
    exact (universalTermTerminates_iff (g := g) (d := d) (c := c)
      body t q n m bodyDone consumerDone).mpr testedReduced

/-- Predicate instantiation transports the predicate-eigenvariable candidate
    to the chosen open formula. -/
def universalPredicateInstance {K} {a : Formula S N (K :: P) G}
    (x : Saturated (.predicate K h) a) (v : Formula S N P (K ++ G)) :
    Saturated h (a.instantiatePredicate v) :=
  Saturated.retypeInstance (predicateAssignmentApply h v a)
    (x.push (.assignPredicate v (.identity h)))

private theorem assignPredicateContext {K} (g : Context S N P G)
    (v : Formula S N P (K ++ G)) :
    mapContext (.assignPredicate v (.identity h)) (weakenPredicate K g) = g := by
  simp only [mapContext]
  rw [funext (predicateAssignmentApply h v), predicateInstanceContext]

private theorem universalPredicateInstance_transport_agrees {K}
    {a : Formula S N (K :: P) G} {g : Context S N P G}
    (p : Tree .full (.predicate K h) (weakenPredicate K g) a)
    (v : Formula S N P (K ++ G)) (accepted : p.check = true) :
    ((p.universalPredicateInstance v).tree.retype rfl
        (predicateAssignmentApply h v a).symm).Agrees
      ((p.transport (.assignPredicate v (.identity h))).tree.retype
        (assignPredicateContext g v) rfl) := by
  refine .intro ?_ (.intro ?_ ?_)
  rw [Tree.retype_check]
  exact (p.universalPredicateInstance v).acceptance accepted
  rw [Tree.retype_check]
  exact p.transportAccepted (.assignPredicate v (.identity h)) accepted
  rw [Tree.shape_retype, Tree.shape_retype,
    Tree.shape_universalPredicateInstance p v accepted,
    p.shape_transport (.assignPredicate v (.identity h)) accepted]

theorem universalPredicateInstanceMember {K}
    {a : Formula S N (K :: P) G} {g : Context S N P G}
    (x : Saturated (.predicate K h) a)
    (p : Tree .full (.predicate K h) (weakenPredicate K g) a)
    (v : Formula S N P (K ++ G)) (member : x.predicate p) :
    (universalPredicateInstance x v).predicate
      (p.universalPredicateInstance v).tree := by
  have mapped := x.transportMember_retype (.assignPredicate v (.identity h))
    p member (assignPredicateContext g v) (predicateAssignmentApply h v a)
  let formula := predicateAssignmentApply h v a
  let q := (p.transport (.assignPredicate v (.identity h))).tree
  let qInstance := q.retype (assignPredicateContext g v) formula
  let qBack := qInstance.retype rfl formula.symm
  let qSingle := q.retype (assignPredicateContext g v) rfl
  have raw := (Saturated.retypeInstanceMember (predicateAssignmentApply h v a)
    (x.push (.assignPredicate v (.identity h))) qInstance).mp mapped
  have qBackAgreesQSingle : qBack.Agrees qSingle := by
    refine .intro ?_ (.intro ?_ ?_)
    rw [Tree.retype_check, Tree.retype_check]
    exact p.transportAccepted (.assignPredicate v (.identity h))
      (x.membersTerminate p member).1
    rw [Tree.retype_check]
    exact p.transportAccepted (.assignPredicate v (.identity h))
      (x.membersTerminate p member).1
    rw [Tree.shape_retype, Tree.shape_retype, Tree.shape_retype]
  have rawSingle := ((x.push (.assignPredicate v (.identity h))).agrees_iff
    qBackAgreesQSingle).mp raw
  change (Saturated.retypeInstance (predicateAssignmentApply h v a)
    (x.push (.assignPredicate v (.identity h)))).predicate
      (p.universalPredicateInstance v).tree
  rw [Saturated.retypeInstanceMember]
  exact ((x.push (.assignPredicate v (.identity h))).agrees_iff
    (universalPredicateInstance_transport_agrees p v
      (x.membersTerminate p member).1)).mpr rawSingle

/-- A test of the transported predicate-eigenvariable candidate is an
    elimination test for the universal-predicate candidate. -/
theorem universalPredicateTest {K} {a : Formula S N (K :: P) G}
    {d : Context S N P G} {c : Formula S N P G}
    (x : Saturated (.predicate K h) a)
    (v : Formula S N P (K ++ G))
    (q : Tree .full h (a.instantiatePredicate v :: d) c)
    (test : Tests (universalPredicateInstance x v).predicate q) :
    Tests (universalPredicate x).predicate (Tree.allPredL v q) := by
  apply (testsClose_iff (universalPredicateSeedTerminates x)
    (Tree.allPredL v q)).mpr
  refine .intro (.intro test.1.1 ?_) ?_
  exact (UnarySweep.allPredL v).terminates q test.1.2
  intro g producer member
  cases member with
  | intro body member =>
    have bodyRun := x.membersTerminate body member
    let .intro n bodyDone := bodyRun.2
    let .intro m consumerDone := test.1.2
    let bodyOne := (body.reduce n).val
    let consumerOne := (q.reduce m).val
    have reducedMember : x.predicate bodyOne :=
      (x.reduceMember_iff body n bodyRun.1).mpr member
    have instanceMember :
        (universalPredicateInstance x v).predicate
          (bodyOne.universalPredicateInstance v).tree :=
      universalPredicateInstanceMember x bodyOne v reducedMember
    have tested : Terminates
        (.cut (bodyOne.universalPredicateInstance v).tree q) :=
      test.2 (bodyOne.universalPredicateInstance v).tree instanceMember
    have instanceFree :
        (bodyOne.universalPredicateInstance v).tree.hasCut = false := by
      change (bodyOne.universalPredicateInstance v).tree.hasCut = false
      rw [(bodyOne.universalPredicateInstance v).cutEq]
      exact bodyDone
    have instanceFinite :
        Terminates (bodyOne.universalPredicateInstance v).tree :=
      terminatesOfCutFree _ instanceFree
    have testedReduced : Terminates
        (.cut (bodyOne.universalPredicateInstance v).tree consumerOne) :=
      (cutReduceRightTerminates_iff
        (bodyOne.universalPredicateInstance v).tree q m instanceFinite).mpr tested
    exact (universalPredicateTerminates_iff (g := g) (d := d) (c := c)
      body v q n m bodyDone consumerDone).mpr testedReduced

end Candidates
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
