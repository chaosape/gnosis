import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateAssignmentEquality

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
open Lucifer.HigherOrder.Quantified (composeSubstitution weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

theorem atomEqualTerms {P G Q H} {k : History S N Q H} (a : Formula S N P G)
    {e f : Assignment k P G} {fs : List (Equational.Fact S N H)} (eq : Assignment.EqualTerms fs e f) :
    UnderFacts fs ((Expression.atom a).eval e).predicate ((Expression.atom a).eval f).predicate := by
  intro R J l m g member
  change CutFree l _ (m.apply (f.apply a))
  change CutFree l g (m.apply (e.apply a)) at member
  rw [<- Assignment.applyTransport] at member |-
  rw [m.factContext]
  apply Derives.rewrite _ member
  change InstanceEquality l _ ((a.substitute (e.transport m).terms).replace (e.transport m).predicates)
    ((a.substitute (f.transport m).terms).replace (f.transport m).predicates)
  rw [<- (eq.transport m).predicates]
  exact .substitute a _ _ _ (eq.transport m).terms

theorem slotEqualTerms {P G Q H K} {k : History S N Q H}
    (i : Inductive.Kernel.Predicate.Slot P K) (args : Substitution S K G)
    {e f : Assignment k P G} {fs : List (Equational.Fact S N H)} (eq : Assignment.EqualTerms fs e f) :
    UnderFacts fs ((Expression.slot i args).eval e).predicate ((Expression.slot i args).eval f).predicate := by
  intro R J l m g member
  change (f.values i).predicate l ((Action.arguments k (composeSubstitution args f.terms)).compose m) _
  change (e.values i).predicate l ((Action.arguments k (composeSubstitution args e.terms)).compose m) g at member
  have vi := congrArg (fun values : Valuation k P => values i) eq.values
  rw [<- vi, m.factContext]
  exact e.respectful i l _ _ _
    ((argumentsEquality _ _ (fun v => Equational.Entails.termSubstitution e.terms f.terms (args v) eq.terms)).transport m)
    g member

theorem factEqualTerms {P G Q H} {k : History S N Q H} (a : Equational.Fact S N G)
    {e f : Assignment k P G} {fs : List (Equational.Fact S N H)} (eq : Assignment.EqualTerms fs e f) :
    UnderFacts fs ((Expression.fact a).eval e).predicate ((Expression.fact a).eval f).predicate := by
  apply UnderFacts.close (factSeedNatural _)
  intro R J l m g member
  let .intro es (.intro eg ep) := member
  subst g
  let ts := fs.map (Equational.Fact.substitute m.terms)
  refine .intro (ts ++ es) (.intro ?_ ?_)
  . rw [m.factContext, List.map_append]
  . rw [Equational.Fact.substituteComposition] at ep |-
    have related {s} (v : Var G s) : Equational.Entails l.terms (ts ++ es)
        (.equal ((e.transport m).terms v) ((f.transport m).terms v)) :=
      ((eq.transport m).terms v).weaken (fun _ mem => List.mem_append_left es mem)
    have original := ep.weaken (fun _ mem => List.mem_append_right ts mem)
    cases a with
    | equal t u =>
      exact .trans (.symm (Equational.Entails.termSubstitution _ _ t related))
        (.trans original (Equational.Entails.termSubstitution _ _ u related))
    | fresh allowed n v =>
      exact .freshCongr (Equational.Entails.termSubstitution _ _ n related)
        (Equational.Entails.termSubstitution _ _ v related) original

theorem nablaEqualTerms {P G Q H s} {k : History S N Q H} (allowed : List.Mem s N)
    (a : Expression S N P (s :: G))
    (step : forall {Q H} {l : History S N Q H} (e f : Assignment l P (s :: G))
      (fs : List (Equational.Fact S N H)), Assignment.EqualTerms fs e f ->
      UnderFacts fs (a.eval e).predicate (a.eval f).predicate)
    {e f : Assignment k P G} {fs : List (Equational.Fact S N H)} (eq : Assignment.EqualTerms fs e f) :
    UnderFacts fs ((a.nabla s allowed).eval e).predicate ((a.nabla s allowed).eval f).predicate := by
  apply UnderFacts.closure
  intro R J l m g member
  let .intro bodies (.intro d (.intro gd hb)) := member
  subst g
  let es := fs.map (Equational.Fact.substitute m.terms)
  let target := a.eval ((f.transport m).fresh s allowed)
  have body := step _ _ _ ((eq.transport m).fresh s allowed) (.fresh s allowed l) (Action.identity _) _ hb
  rw [Action.contextIdentity] at body
  have facts : (es.map (Equational.Fact.substitute (weakeningSubstitution s))).map (Formula.fact (P := R)) =
      weakenTerm s (es.map Formula.fact) := by
    simp only [weakenTerm, List.map_map, Function.comp_def, Formula.factSubstitute]
  rw [facts] at body
  have opened : target.predicate (.fresh s allowed l) (Action.identity _)
      (bodies ++ weakenTerm s (es.map Formula.fact ++ d)) := by
    apply closedPerm target.closed target.natural _ body
    simp only [weakenTerm, List.map_append]
    have perm : ((weakenTerm s (es.map Formula.fact) ++ bodies) ++ weakenTerm s d).Perm
        ((bodies ++ weakenTerm s (es.map Formula.fact)) ++ weakenTerm s d) :=
      List.perm_append_comm.append_right _
    simpa only [List.append_assoc, weakenTerm] using perm
  have raw : block s allowed a f l m (bodies.map (Formula.nabla s allowed) ++ (es.map Formula.fact ++ d)) :=
    .intro bodies (.intro _ (.intro rfl opened))
  refine @closedPerm S N Q H k (close (block s allowed a f)) (closeClosed _) (closeNatural _)
    R J l m _ _ ?_ (@enter S N Q H k (block s allowed a f) (blockNatural s allowed a f) R J l m _ raw)
  rw [m.factContext]
  have perm : ((bodies.map (Formula.nabla s allowed) ++ es.map Formula.fact) ++ d).Perm
      ((es.map Formula.fact ++ bodies.map (Formula.nabla s allowed)) ++ d) := List.perm_append_comm.append_right _
  simpa only [List.append_assoc] using perm

/-- Formula interpretation respects equationally related term assignments.
    Predicate values are arbitrary respectful candidates, including under
    impredicative binders. No semantic validity or cut theorem is used. -/
theorem interpretationEqualTerms {P G} (a : Formula S N P G) :
    forall {Q H} {k : History S N Q H} (e f : Assignment k P G) (fs : List (Equational.Fact S N H)),
      Assignment.EqualTerms fs e f -> UnderFacts fs ((interpretation a).eval e).predicate ((interpretation a).eval f).predicate := by
  induction a with
  | fixed a =>
    intro Q H k e f fs eq
    cases a <;> first
      | exact UnderFacts.refl _
      | exact factEqualTerms _ eq
      | exact atomEqualTerms _ eq
  | pred i args => intro Q H k e f fs eq; exact slotEqualTerms i args eq
  | tensor a b ih jh => intro Q H k e f fs eq; exact UnderFacts.tensor (ih e f fs eq) (jh e f fs eq)
  | lolli a b ih jh => intro Q H k e f fs eq; exact UnderFacts.lolli (ih f e fs eq.symm) (jh e f fs eq)
  | conj a b ih jh => intro Q H k e f fs eq; exact UnderFacts.conj (ih e f fs eq) (jh e f fs eq)
  | plus a b ih jh => intro Q H k e f fs eq; exact UnderFacts.plus (ih e f fs eq) (jh e f fs eq)
  | bang a ih => intro Q H k e f fs eq; exact UnderFacts.bang (ih e f fs eq)
  | all s a ih =>
    intro Q H k e f fs eq
    apply UnderFacts.universal
    intro R J l m t
    exact ih _ _ _ ((eq.transport m).term t)
  | ex s a ih =>
    intro Q H k e f fs eq
    apply UnderFacts.existential
    intro R J l m t
    exact ih _ _ _ ((eq.transport m).term t)
  | allPred K a ih =>
    intro Q H k e f fs eq
    apply UnderFacts.universal
    intro R J l m p
    exact ih _ _ _ ((eq.transport m).predicate p)
  | exPred K a ih =>
    intro Q H k e f fs eq
    apply UnderFacts.existential
    intro R J l m p
    exact ih _ _ _ ((eq.transport m).predicate p)
  | nabla s allowed a ih =>
    intro Q H k e f fs eq
    exact nablaEqualTerms allowed (interpretation a) (fun e f fs eq => ih e f fs eq) eq

theorem interpretationRespectsArguments {P G Q H K} {k : History S N Q H}
    (a : Formula S N P (K ++ G)) (e : Assignment k P G) :
    RespectsArguments ((interpretation a).eval (e.arguments K)).predicate := by
  intro R J l m n fs eq g member
  have result := interpretationEqualTerms a _ _ fs (e.argumentsEqual eq) l (Action.identity l) g
  rw [Action.contextIdentity] at result
  rw [Expression.natural, Expression.natural] at result
  simp only [Saturated.reindex, reindex, Action.rightIdentity] at result
  exact result member

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
