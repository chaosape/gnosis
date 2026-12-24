import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateFreshAssignment

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates.Assignment
variable {S : Signature} {N : List (Ty S.arity)} {P G Q H R J}
variable {h : History S N P G} {k : History S N Q H} {l : History S N R J}

/-- Labels must be induced by one map of the entire source history.
    Candidate values remain arbitrary represented, equality-respecting
    candidates. In particular,
    this does not restrict predicate quantification to formula interpretations. -/
def Admissible (h : History S N P G) (e : Assignment k P G) : Prop :=
  exists m : Action h k, @Eq (Substitution S G H) e.terms m.terms /\
    @Eq (Replacement S N P Q H) e.predicates m.predicates

theorem Admissible.transport {e : Assignment k P G} (he : e.Admissible h) (n : Action k l) :
    (e.transport n).Admissible h := by
  let .intro m (.intro ht hp) := he
  refine .intro (m.compose n) ?_
  change @Eq (Substitution S G J) (Lucifer.HigherOrder.Quantified.composeSubstitution e.terms n.terms)
      (Lucifer.HigherOrder.Quantified.composeSubstitution m.terms n.terms) /\
    @Eq (Replacement S N P R J) (Replacement.compose e.predicates n.terms n.predicates)
      (Replacement.compose m.predicates n.terms n.predicates)
  rw [ht, hp]
  exact .intro rfl rfl

theorem Admissible.term {e : Assignment k P G} (he : e.Admissible h) {s} (t : Term S H s) :
    (e.term t).Admissible (.ordinary s h) := by
  let .intro m (.intro ht hp) := he
  let .intro w (.intro wt wp) := m.represented
  refine .intro (Action.ofMap (.assignTerm t w)) ?_
  change @Eq (Substitution S (s :: G) H) (Scoped.History.assign t e.terms) (Scoped.History.assign t w.terms) /\
    @Eq (Replacement S N P Q H) e.predicates w.predicates
  rw [ht, hp, wt, wp]
  exact .intro rfl rfl

theorem Admissible.predicate {e : Assignment k P G} (he : e.Admissible h) {K} (p : Parameter k K) :
    (e.predicate p).Admissible (.predicate K h) := by
  let .intro m (.intro ht hp) := he
  let .intro w (.intro wt wp) := m.represented
  refine .intro (Action.ofMap (.assignPredicate p.label w)) ?_
  change @Eq (Substitution S G H) e.terms w.terms /\
    @Eq (Replacement S N (K :: P) Q H) (Replacement.cons p.label e.predicates) (Replacement.cons p.label w.predicates)
  rw [ht, hp, wt, wp]
  exact .intro rfl rfl

theorem Admissible.fresh {e : Assignment k P G} (he : e.Admissible h)
    (s : Ty S.arity) (allowed : List.Mem s N) :
    (e.fresh s allowed).Admissible (.fresh s allowed h) := by
  let .intro m (.intro ht hp) := he
  refine .intro (m.liftFresh s allowed) ?_
  change @Eq (Substitution S (s :: G) (s :: H))
      (Lucifer.HigherOrder.Quantified.liftSubstitution s e.terms)
      (Lucifer.HigherOrder.Quantified.liftSubstitution s m.terms) /\
    @Eq (Replacement S N P Q (s :: H))
      (Replacement.mapTerms e.predicates (Lucifer.HigherOrder.Quantified.weakeningSubstitution s))
      (Replacement.mapTerms m.predicates (Lucifer.HigherOrder.Quantified.weakeningSubstitution s))
  rw [ht, hp]
  exact .intro rfl rfl

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates.Assignment
