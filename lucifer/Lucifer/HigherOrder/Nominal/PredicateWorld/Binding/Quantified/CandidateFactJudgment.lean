import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateJudgment

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

theorem Assignment.Admissible.fact {Q H} {k : History S N Q H} {e : Assignment k P G}
    (he : e.Admissible h) {f : Equational.Fact S N G} (pf : HistoryProves h f) :
    HistoryProves k (f.substitute e.terms) := by
  let .intro m (.intro ht _) := he
  rw [ht]
  exact m.factTransport pf

theorem factIntroduce {f : Equational.Fact S N G} (pf : HistoryProves h f) :
    Included unit.predicate (factCandidate (h := h) f).predicate := by
  apply closeLeast (factCandidate f).closed
  intro Q H k m g hg
  change g = [] at hg
  subst g
  exact enter (factSeedNatural f) k m [] (.intro [] (.intro rfl (m.factTransport pf)))

theorem factDrop (f : Equational.Fact S N G) : Included (factCandidate (h := h) f).predicate unit.predicate := by
  apply closeLeast unit.closed
  intro Q H k m g hg
  let .intro fs (.intro eq _) := hg
  subst g
  intro R J l n d c test
  have p := test.here (g := []) rfl
  change CutFree l d c at p
  rw [n.factContext]
  exact p.dropFacts _

theorem factCopy (f : Equational.Fact S N G) :
    Included (factCandidate (h := h) f).predicate
      (tensor (factCandidate f).predicate (factCandidate f).predicate) := by
  apply closeLeast (closeClosed _)
  intro Q H k m g member R J l n d c test
  let .intro es (.intro eq _) := member
  subst g
  have copy : (factCandidate f).predicate l (m.compose n) (n.context (es.map Formula.fact)) :=
    enter (factSeedNatural f) l _ _ (factSeedNatural f m n _ member)
  have both : tensor (factCandidate f).predicate (factCandidate f).predicate l (m.compose n)
      (n.context (es.map Formula.fact) ++ n.context (es.map Formula.fact)) :=
    tensorIntro (closeNatural _) (closeNatural _) @copy @copy
  have result := both l (Action.identity l) d c
  simp only [Action.rightIdentity, Action.contextIdentity] at result
  have proof := result test
  rw [n.factContext] at proof |-
  exact proof.contractFacts _

theorem Realizes.contractFact {g : Context S N P G} {c : Formula S N P G}
    (f : Equational.Fact S N G) (premise : Realizes h (.fact f :: .fact f :: g) c) :
    Realizes h (.fact f :: g) c := by
  intro Q H k e ea he R J l m d hd
  change tensor ((interpretation (.fact f)).eval e).predicate (context e g) l m d at hd
  rw [interpretationFact] at hd
  have value : tensor (tensor (factCandidate (f.substitute e.terms)).predicate
      (factCandidate (f.substitute e.terms)).predicate) (context e g) l m d :=
    tensorMono (factCopy _) (fun _ _ _ p => p) l m d hd
  rw [predicateEq (tensorAssoc (closeNatural _) (closeNatural _) (contextNatural e g))] at value
  apply premise e ea he l m d
  change tensor ((interpretation (.fact f)).eval e).predicate
    (tensor ((interpretation (.fact f)).eval e).predicate (context e g)) l m d
  rwa [interpretationFact]

theorem Realizes.factRight {g : Context S N P G} {f : Equational.Fact S N G}
    (pf : HistoryProves h f) (premise : Realizes h g (.fixed .one)) : Realizes h g (.fact f) := by
  intro Q H k e ea he R J l m d hd
  rw [interpretationFact]
  exact factIntroduce (ea.fact pf) l m d (premise e ea he l m d hd)

theorem Realizes.factLeft {g : Context S N P G} {c : Formula S N P G}
    (f : Equational.Fact S N G) (premise : Realizes h g c) : Realizes h (.fact f :: g) c := by
  intro Q H k e ea he R J l m d hd
  change tensor ((interpretation (.fact f)).eval e).predicate (context e g) l m d at hd
  rw [interpretationFact] at hd
  have value : tensor unit.predicate (context e g) l m d :=
    tensorMono (factDrop (f.substitute e.terms)) (fun _ _ _ p => p) l m d hd
  rw [predicateEq (tensorUnit (contextClosed e g) (contextNatural e g))] at value
  exact premise e ea he l m d value

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
