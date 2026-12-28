import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CandidateTransport

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Candidates
variable {P G Q H R J} {h : History S N P G} {k : History S N Q H} {l : History S N R J}
    {g : Context S N P G} {a : Formula S N P G}

/-- Instantiating a terminating predicate consumer preserves termination.
    Acceptance comes from the transport result and termination comes from its
    exact sweep shape, without assuming global cut termination. -/
theorem Tree.existentialPredicateInstanceTerminates {K}
    {body : Formula S N (K :: P) G} {c : Formula S N P G}
    (q : Tree .full (.predicate K h) (body :: weakenPredicate K g)
      (c.rename (fun i => .there i)))
    (v : Formula S N P (K ++ G)) (checkedRun : Candidates.CheckedTerminating q) :
    Candidates.CheckedTerminating (q.existentialPredicateInstance v).tree := by
  have accepted := (q.existentialPredicateInstance v).acceptance checkedRun.1
  have shape := Tree.shape_existentialPredicateInstance q v checkedRun.1
  exact .intro accepted
    ((Tree.sameShape_terminates_iff
      (q.existentialPredicateInstance v).tree q accepted checkedRun.1 shape).mpr checkedRun.2)

/-- The two routes through the diagram agree at every transported
    member, with no surjectivity requirement on the maps. -/
theorem Saturated.pushCompose_iff (x : Saturated h a) (p : Tree .full h g a)
    (m : WorldMap h k) (n : WorldMap k l) (ok : p.check = true) :
    ((x.push m).push n).predicate ((p.transport m).tree.transport n).tree <->
      (x.push (m.compose n)).predicate (p.transport (m.compose n)).tree := by
  rw [Saturated.transportMember_iff _ _ _ (p.transportAccepted m ok),
    x.transportMember_iff m p ok, x.transportMember_iff _ p ok]

/-- Candidate observations cannot distinguish the composed transport
    from the two individual transports, even at an arbitrary target. -/
theorem Saturated.composeMember_iff (m : WorldMap h k) (n : WorldMap k l)
    (x : Saturated l ((m.compose n).apply a)) (p : Tree .full h g a) (ok : p.check = true) :
    x.predicate (((p.transport m).tree.transport n).tree.retype (composeContext m n g)
      (m.applyComposition n a)) <-> x.predicate (p.transport (m.compose n)).tree :=
  x.agrees_iff (p.transport_compose m n ok)

section Instances

/- The runner instantiates the residual of the eigenbody. These laws
   remove that evaluation order from the interpretation obligation.
   Membership of the original instance remains a separate premise. -/

theorem Saturated.universalTermInstance_iff {s} {body : Formula S N P (s :: G)}
    (p : Tree .full (.ordinary s h) (weakenTerm s g)
      body)
    (v : Term S G s) (x : Saturated h (body.instantiateTerm v))
    (n : Nat) (ok : p.check = true) :
    x.predicate ((p.reduce n).val.universalTermInstance v).tree <->
      x.predicate (p.universalTermInstance v).tree := by
  have accepted := (p.universalTermInstance v).acceptance ok
  refine Iff.trans (x.agrees_iff ?_) (x.reduceMember_iff _ n accepted)
  refine .intro (TransportResult.acceptance _ (p.reduceAccepted n ok))
    (.intro (Tree.reduceAccepted _ n accepted) ?_)
  rw [Tree.shape_universalTermInstance _ v (p.reduceAccepted n ok),
    p.shape_reduce n ok, Tree.shape_reduce _ n accepted, p.shape_universalTermInstance v ok]

theorem Saturated.existentialTermInstance_iff {s} {body : Formula S N P (s :: G)}
    {c : Formula S N P G} (p : Tree .full (.ordinary s h) (body :: weakenTerm s g)
      (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
    (v : Term S G s) (x : Saturated h (body.instantiateTerm v))
    (n : Nat) (ok : p.check = true) :
    Tests x.predicate ((p.reduce n).val.existentialTermInstance v).tree <->
      Tests x.predicate (p.existentialTermInstance v).tree := by
  have accepted := (p.existentialTermInstance v).acceptance ok
  refine Iff.trans (x.agreesTests_iff ?_) (x.reduceTests_iff _ n accepted)
  refine .intro (TransportResult.acceptance _ (p.reduceAccepted n ok))
    (.intro (Tree.reduceAccepted _ n accepted) ?_)
  rw [Tree.shape_existentialTermInstance _ v (p.reduceAccepted n ok),
    p.shape_reduce n ok, Tree.shape_reduce _ n accepted, p.shape_existentialTermInstance v ok]

theorem Saturated.universalPredicateInstance_iff {K} {body : Formula S N (K :: P) G}
    (p : Tree .full (.predicate K h) (weakenPredicate K g)
      body)
    (v : Formula S N P (K ++ G)) (x : Saturated h (body.instantiatePredicate v))
    (n : Nat) (ok : p.check = true) :
    x.predicate ((p.reduce n).val.universalPredicateInstance v).tree <->
      x.predicate (p.universalPredicateInstance v).tree := by
  have accepted := (p.universalPredicateInstance v).acceptance ok
  refine Iff.trans (x.agrees_iff ?_) (x.reduceMember_iff _ n accepted)
  refine .intro (TransportResult.acceptance _ (p.reduceAccepted n ok))
    (.intro (Tree.reduceAccepted _ n accepted) ?_)
  rw [Tree.shape_universalPredicateInstance _ v (p.reduceAccepted n ok),
    p.shape_reduce n ok, Tree.shape_reduce _ n accepted, p.shape_universalPredicateInstance v ok]

theorem Saturated.existentialPredicateInstance_iff {K} {body : Formula S N (K :: P) G}
    {c : Formula S N P G} (p : Tree .full (.predicate K h) (body :: weakenPredicate K g)
      (c.rename (fun i => .there i)))
    (v : Formula S N P (K ++ G)) (x : Saturated h (body.instantiatePredicate v))
    (n : Nat) (ok : p.check = true) :
    Tests x.predicate ((p.reduce n).val.existentialPredicateInstance v).tree <->
      Tests x.predicate (p.existentialPredicateInstance v).tree := by
  have accepted := (p.existentialPredicateInstance v).acceptance ok
  refine Iff.trans (x.agreesTests_iff ?_) (x.reduceTests_iff _ n accepted)
  refine .intro (TransportResult.acceptance _ (p.reduceAccepted n ok))
    (.intro (Tree.reduceAccepted _ n accepted) ?_)
  rw [Tree.shape_existentialPredicateInstance _ v (p.reduceAccepted n ok),
    p.shape_reduce n ok, Tree.shape_reduce _ n accepted, p.shape_existentialPredicateInstance v ok]

end Instances
end Candidates

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
