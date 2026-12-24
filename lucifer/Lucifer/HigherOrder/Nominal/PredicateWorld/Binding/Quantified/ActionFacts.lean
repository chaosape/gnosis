import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.ActionArguments

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
variable {S : Signature} {N : List (Ty S.arity)}

theorem Action.factTransport {P Q G H} {h : History S N P G} {k : History S N Q H}
    {f : Equational.Fact S N G} (m : Action h k) (p : HistoryProves h f) :
    HistoryProves k (f.substitute m.terms) := by
  let .intro w (.intro ht _) := m.represented
  rw [ht]
  exact historyFactTransport p w

theorem Action.applyFact {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : Action h k) (f : Equational.Fact S N G) : m.apply (.fact f) = .fact (f.substitute m.terms) := by
  simp only [Action.apply, Formula.factSubstitute, Formula.factReplace]

theorem Action.assumedFactTransport {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : Action h k) {fs : List (Equational.Fact S N G)} {f : Equational.Fact S N G}
    (p : Equational.Entails h.terms fs f) :
    Equational.Entails k.terms (fs.map (Equational.Fact.substitute m.terms)) (f.substitute m.terms) := by
  let .intro w (.intro ht _) := m.represented
  rw [ht]
  exact Quantified.assumedFactTransport p w

theorem Action.assumedConflictTransport {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : Action h k) {fs : List (Equational.Fact S N G)} (p : Equational.Inconsistent h.terms fs) :
    Equational.Inconsistent k.terms (fs.map (Equational.Fact.substitute m.terms)) := by
  let .intro s (.intro allowed (.intro t pf)) := p
  exact .intro s (.intro allowed (.intro (subst m.terms t) (m.assumedFactTransport pf)))

theorem Action.factContext {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : Action h k) (fs : List (Equational.Fact S N G)) :
    m.context (fs.map Formula.fact) = (fs.map (Equational.Fact.substitute m.terms)).map Formula.fact := by
  simp only [Action.context, List.map_map, Function.comp_def, Action.applyFact]

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
