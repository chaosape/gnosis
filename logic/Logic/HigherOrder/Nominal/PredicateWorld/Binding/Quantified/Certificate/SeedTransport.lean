import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates
variable {S : Signature} {N : List (Ty S.arity)}

/-- Transport of the concrete cut-free seed is checked for every legal world
    map. This is not a transport theorem for arbitrary saturated members. -/
theorem cutFreeTransport {P Q G H} {h : History S N P G} {k : History S N Q H} {g a}
    (p : Tree .full h g a) (m : WorldMap h k) (member : cutFree p) :
    cutFree (p.transport m).tree :=
  .intro ((p.transport m).acceptance member.1) ((p.transport m).cutEq.trans member.2)

theorem cutFreeTransportMember {P Q G H} {h : History S N P G} {k : History S N Q H} {g a}
    (p : Tree .full h g a) (m : WorldMap h k) (member : cutFree p) :
    (cutFreeCandidate k (m.apply a)).predicate (p.transport m).tree :=
  enter cutFreeNormalizing _ (cutFreeTransport p m member)

/-- Principal captured substitutions preserve the seed and hence give actual
    membership in the destination candidate. Witnesses are unrestricted beyond
    their existing type/history indices. These are not the still-open formula
    interpretation/substitution lemmas for arbitrary candidate assignments. -/
theorem cutFreeUniversalTerm {P G s} {h : History S N P G} {g a}
    (p : Tree .full (.ordinary s h) (weakenTerm s g) a) (t : Term S G s) (member : cutFree p) :
    (cutFreeCandidate h (a.instantiateTerm t)).predicate (p.universalTermInstance t).tree :=
  cutFreeMember _ ((p.universalTermInstance t).acceptance member.1)
    ((p.universalTermInstance t).cutEq.trans member.2)

theorem cutFreeExistentialTerm {P G s} {h : History S N P G} {g a c}
    (p : Tree .full (.ordinary s h) (a :: weakenTerm s g)
      (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
    (t : Term S G s) (member : cutFree p) :
    (cutFreeCandidate h c).predicate (p.existentialTermInstance t).tree :=
  cutFreeMember _ ((p.existentialTermInstance t).acceptance member.1)
    ((p.existentialTermInstance t).cutEq.trans member.2)

theorem cutFreeUniversalPredicate {P G K} {h : History S N P G} {g a}
    (p : Tree .full (.predicate K h) (weakenPredicate K g) a)
    (v : Formula S N P (K ++ G)) (member : cutFree p) :
    (cutFreeCandidate h (a.instantiatePredicate v)).predicate (p.universalPredicateInstance v).tree :=
  cutFreeMember _ ((p.universalPredicateInstance v).acceptance member.1)
    ((p.universalPredicateInstance v).cutEq.trans member.2)

theorem cutFreeExistentialPredicate {P G K} {h : History S N P G} {g a c}
    (p : Tree .full (.predicate K h) (a :: weakenPredicate K g) (c.rename (fun i => .there i)))
    (v : Formula S N P (K ++ G)) (member : cutFree p) :
    (cutFreeCandidate h c).predicate (p.existentialPredicateInstance v).tree :=
  cutFreeMember _ ((p.existentialPredicateInstance v).acceptance member.1)
    ((p.existentialPredicateInstance v).cutEq.trans member.2)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates
