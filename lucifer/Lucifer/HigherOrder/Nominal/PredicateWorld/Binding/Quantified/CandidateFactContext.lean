import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateFactJudgment

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- A raw realizing context supplies every requested fact through one common
    finite equational theory. Only pure tests occur in this context. -/
def factsSeed (fs : List (Equational.Fact S N G)) : Predicate h := fun k m g =>
  exists es : List (Equational.Fact S N _), g = es.map Formula.fact /\
    forall f, List.Mem f fs -> Equational.Entails k.terms es (f.substitute m.terms)

theorem factsSeedNatural (fs : List (Equational.Fact S N G)) : Natural (factsSeed (h := h) fs) := by
  intro Q R H J k l m n g hg
  let .intro es (.intro eq supply) := hg
  subst g
  refine .intro (es.map (Equational.Fact.substitute n.terms)) (.intro (n.factContext es) ?_)
  intro f member
  have result := n.assumedFactTransport (supply f member)
  rwa [Equational.Fact.substituteComposition] at result

theorem factsSeedCons (f : Equational.Fact S N G) (fs : List (Equational.Fact S N G))
    {Q H} {k : History S N Q H} {m : Action h k} {g d}
    (first : factSeed f k m g) (rest : factsSeed fs k m d) : factsSeed (f :: fs) k m (g ++ d) := by
  let .intro es (.intro eg ep) := first
  let .intro ts (.intro td tp) := rest
  subst g
  subst d
  refine .intro (es ++ ts) (.intro List.map_append.symm ?_)
  intro a member
  cases member with
  | head => exact ep.weaken (fun _ mem => List.mem_append_left ts mem)
  | tail _ mem => exact (tp a mem).weaken (fun _ mem => List.mem_append_right es mem)

theorem contextFactsSupply {Q H} {k : History S N Q H} (e : Assignment k P G)
    (fs : List (Equational.Fact S N G)) :
    Included (context e (fs.map Formula.fact)) (close (factsSeed (fs.map (Equational.Fact.substitute e.terms)))) := by
  induction fs with
  | nil =>
    apply closeMono
    intro R J l m g hg
    exact .intro [] (.intro hg (fun _ mem => nomatch mem))
  | cons f fs ih =>
    change Included (tensor ((interpretation (.fact f)).eval e).predicate (context e (fs.map Formula.fact))) _
    rw [interpretationFact]
    apply tensorElim (closeClosed _)
    intro R J l m g d hg hd
    refine @appendBoth S N Q H k (factSeed (f.substitute e.terms))
      (factsSeed (fs.map (Equational.Fact.substitute e.terms)))
      (close (factsSeed ((f :: fs).map (Equational.Fact.substitute e.terms))))
      (closeClosed _) (closeNatural _) R J l m g d ?_ (factSeedNatural _) @hg (ih l m d hd)
    intro T L v n q r hq hr
    exact enter (factsSeedNatural _) v _ _ (factsSeedCons _ _ hq hr)

theorem Assignment.Admissible.assumedFact {Q H} {k : History S N Q H} {e : Assignment k P G}
    (he : e.Admissible h) {fs : List (Equational.Fact S N G)} {f : Equational.Fact S N G}
    (pf : Equational.Entails h.terms fs f) :
    Equational.Entails k.terms (fs.map (Equational.Fact.substitute e.terms)) (f.substitute e.terms) := by
  let .intro m (.intro ht _) := he
  rw [ht]
  exact m.assumedFactTransport pf

theorem factsSeedEntails {fs : List (Equational.Fact S N G)} {f : Equational.Fact S N G}
    (pf : Equational.Entails h.terms fs f) : Included (factsSeed (h := h) fs) (factSeed f) := by
  intro Q H k m g hg
  let .intro es (.intro eq supply) := hg
  refine .intro es (.intro eq ?_)
  apply (m.assumedFactTransport pf).replace
  intro a member
  let .intro b (.intro mem eq) := List.mem_map.mp member
  subst a
  exact supply b mem

theorem Realizes.facts {fs : List (Equational.Fact S N G)} {f : Equational.Fact S N G}
    (pf : Equational.Entails h.terms fs f) : Realizes h (fs.map Formula.fact) (.fact f) := by
  intro Q H k e ea he R J l m g hg
  rw [interpretationFact]
  exact closeMono (factsSeedEntails (ea.assumedFact pf)) l m g (contextFactsSupply e fs l m g hg)

theorem factsSeedConflict {fs : List (Equational.Fact S N G)} (pf : Equational.Inconsistent h.terms fs) :
    Included (factsSeed (h := h) fs) bottom.predicate := by
  intro Q H k m g hg
  let .intro es (.intro eq supply) := hg
  subst g
  have conflict : Equational.Inconsistent k.terms es := by
    let .intro s (.intro allowed (.intro t pr)) := pf
    refine .intro s (.intro allowed (.intro (subst m.terms t) ?_))
    apply (m.assumedFactTransport pr).replace
    intro a member
    let .intro b (.intro mem eq) := List.mem_map.mp member
    subst a
    exact supply b mem
  intro R J l n d c test
  rw [n.factContext]
  exact .absurdFacts (n.assumedConflictTransport conflict)

theorem Realizes.absurdFacts {fs : List (Equational.Fact S N G)} (pf : Equational.Inconsistent h.terms fs)
    (g : Context S N P G) (c : Formula S N P G) : Realizes h (fs.map Formula.fact ++ g) c := by
  intro Q H k e ea he
  rw [contextAppend]
  apply tensorElim ((interpretation c).eval e).closed
  intro R J l m d r hd hr
  have conflict : Equational.Inconsistent k.terms (fs.map (Equational.Fact.substitute e.terms)) := by
    let .intro s (.intro allowed (.intro t pr)) := pf
    exact .intro s (.intro allowed (.intro (subst e.terms t) (ea.assumedFact pr)))
  have impossible : bottom.predicate l m d :=
    closeLeast bottom.closed (factsSeedConflict conflict) l m d (contextFactsSupply e fs l m d hd)
  apply appendLeft ((interpretation c).eval e).closed _ impossible
  intro T L v n q no
  exact no.elim

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
