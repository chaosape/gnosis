import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateFactContext

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
variable {S : Signature} {N : List (Ty S.arity)}

theorem instanceEqualityRealizes {P G Q H} {h : History S N P G} {k : History S N Q H}
    {fs : List (Equational.Fact S N G)} {a b : Formula S N P G}
    (eq : InstanceEquality h fs a b) (e : Assignment k P G) (ea : e.Admissible h)
    (es : List (Equational.Fact S N H))
    (supply : forall f, List.Mem f fs -> Equational.Entails k.terms es (f.substitute e.terms)) :
    UnderFacts es ((interpretation a).eval e).predicate ((interpretation b).eval e).predicate := by
  cases eq with
  | substitute body sigma tau labels related =>
    rw [interpretationReplace, interpretationReplace, interpretationSubstitute, interpretationSubstitute]
    apply interpretationEqualTerms
    refine .mk ?_ rfl rfl
    intro s v
    exact (ea.assumedFact (related v)).replace (by
      intro f mem
      let .intro a (.intro ha eq) := List.mem_map.mp mem
      subst f
      exact supply a ha)

/-- An equality premise is realized by an arbitrary finite fact theory,
    not necessarily by the literal source tests. Entailment substitutes that
    theory before congruence is applied. This closes the principal fact-cut
    case without assuming the object cut theorem. -/
theorem Realizes.rewrite {P G} {h : History S N P G} {fs : List (Equational.Fact S N G)}
    {g : Context S N P G} {a b : Formula S N P G}
    (eq : InstanceEquality h fs a b) (premise : Realizes h g a) :
    Realizes h (fs.map Formula.fact ++ g) b := by
  intro Q H k e ea he
  rw [contextAppend]
  apply tensorElim ((interpretation b).eval e).closed
  intro R J l m d r hd hr
  apply appendLeft ((interpretation b).eval e).closed _ (contextFactsSupply e fs l m d hd)
  intro T L v n q hq
  let .intro es (.intro qeq supply) := hq
  subst q
  have value := premise e ea he v (m.compose n) _ (contextNatural e g m n r hr)
  have ready : ((interpretation a).eval (e.transport (m.compose n))).predicate v (Action.identity v) (n.context r) := by
    rw [evaluationHere]
    exact value
  have result := instanceEqualityRealizes eq (e.transport (m.compose n)) (ea.transport _) es (by
    intro f mem
    have pf := supply (f.substitute e.terms) (List.mem_map.mpr (.intro f (.intro mem rfl)))
    rw [Equational.Fact.substituteComposition] at pf
    exact pf)
      v (Action.identity v) _ ready
  rw [Action.contextIdentity, evaluationHere] at result
  exact result

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
