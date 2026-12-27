import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InstanceTransport
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.QuantifierInteraction
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.QuantifierCandidates

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Candidates
variable {P G} {h : History S N P G}

/-- A consumer of an existential term is suitable when its transported
    instance is a test for every witness candidate. -/
structure ExistentialTermTest {s} {a : Formula S N P (s :: G)} {d : Context S N P G}
    {c : Formula S N P G}
    (x : (t : Term S G s) -> Saturated h (a.instantiateTerm t))
    (q : Tree .full (.ordinary s h) (a :: weakenTerm s d)
      (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))) : Prop where
  normal : Normal q
  instanceTest : forall t : Term S G s,
    Tests (x t).predicate (q.existentialTermInstance t).tree

/-- Existential term elimination is a test of the saturated existential
    candidate when every witness instance of the consumer tests its
    corresponding candidate. -/
theorem existentialTermTest {s} {a : Formula S N P (s :: G)}
    {d : Context S N P G} {c : Formula S N P G}
    (x : (t : Term S G s) -> Saturated h (a.instantiateTerm t))
    (q : Tree .full (.ordinary s h) (a :: weakenTerm s d)
      (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
    (test : ExistentialTermTest x q) :
    Tests (existential x).predicate (Tree.exL q) := by
  apply (testsClose_iff (existentialSeedNormalizing x) (Tree.exL q)).mpr
  refine .intro (.intro test.normal.1 ?_) ?_
  exact UnarySweep.exL.terminates q test.normal.2
  intro g producer member
  cases member with
  | intro t body member =>
    have bodyNormal := (x t).normalizing body member
    let .intro n bodyDone := bodyNormal.2
    let .intro m consumerDone := test.normal.2
    let bodyOne := (body.reduce n).val
    have bodyAccepted := Tree.reduceAccepted body n bodyNormal.1
    have consumerAccepted := Tree.reduceAccepted q m test.normal.1
    have reducedMember : (x t).predicate bodyOne :=
      ((x t).reduceMember_iff body n bodyNormal.1).mpr member
    have reducedTest : Tests (x t).predicate
        ((q.reduce m).val.existentialTermInstance t).tree :=
      ((x t).existentialTermInstance_iff q t m test.normal.1).mpr
        (test.instanceTest t)
    have testedReduced : Terminates
        (.cut bodyOne ((q.reduce m).val.existentialTermInstance t).tree) :=
      reducedTest.2 bodyOne reducedMember
    exact (existentialTermTerminates_iff (g := g) (d := d) (c := c)
      t body q n m bodyDone consumerDone).mpr testedReduced

/-- A consumer of a predicate existential is suitable when every instantiated
    open predicate consumer is a test for the corresponding formula candidate. -/
structure ExistentialPredicateTest {K} {a : Formula S N (K :: P) G}
    {d : Context S N P G} {c : Formula S N P G}
    (x : (v : Formula S N P (K ++ G)) ->
      Saturated h (a.instantiatePredicate v))
    (q : Tree .full (.predicate K h) (a :: weakenPredicate K d)
      (c.rename (fun i => .there i))) : Prop where
  normal : Normal q
  instanceTest : forall v : Formula S N P (K ++ G),
    Tests (x v).predicate (q.existentialPredicateInstance v).tree

/-- Existential predicate elimination is a test of the saturated existential
    candidate when every open-formula instance tests the corresponding
    candidate. -/
theorem existentialPredicateTest {K} {a : Formula S N (K :: P) G}
    {d : Context S N P G} {c : Formula S N P G}
    (x : (v : Formula S N P (K ++ G)) ->
      Saturated h (a.instantiatePredicate v))
    (q : Tree .full (.predicate K h) (a :: weakenPredicate K d)
      (c.rename (fun i => .there i)))
    (test : ExistentialPredicateTest x q) :
    Tests (existentialPredicate (value := fun v : Formula S N P (K ++ G) => v) x).predicate
      (Tree.exPredL q) := by
  apply (testsClose_iff
    (existentialPredicateSeedNormalizing
      (value := fun v : Formula S N P (K ++ G) => v) x)
    (Tree.exPredL q)).mpr
  refine .intro (.intro test.normal.1 ?_) ?_
  exact UnarySweep.exPredL.terminates q test.normal.2
  intro g producer member
  cases member with
  | intro v body member =>
    have bodyNormal := (x v).normalizing body member
    let .intro n bodyDone := bodyNormal.2
    let .intro m consumerDone := test.normal.2
    let bodyOne := (body.reduce n).val
    have reducedMember : (x v).predicate bodyOne :=
      ((x v).reduceMember_iff body n bodyNormal.1).mpr member
    have reducedTest : Tests (x v).predicate
        ((q.reduce m).val.existentialPredicateInstance v).tree :=
      ((x v).existentialPredicateInstance_iff q v m test.normal.1).mpr
        (test.instanceTest v)
    have testedReduced : Terminates
        (.cut bodyOne ((q.reduce m).val.existentialPredicateInstance v).tree) :=
      reducedTest.2 bodyOne reducedMember
    exact (existentialPredicateTerminates_iff (g := g) (d := d) (c := c)
      v body q n m bodyDone consumerDone).mpr testedReduced

end Candidates
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
