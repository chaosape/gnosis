import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateOperations
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.ActionFacts
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.FactStructural

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Every saturated candidate admits weakening by pure tests, independently
    of the formula that it might represent. -/
theorem Closed.dropFacts {x : Predicate h} (cx : Closed x) (nx : Natural x)
    {Q H} {k : History S N Q H} {m : Action h k} (fs : List (Equational.Fact S N H))
    {g} (member : x k m g) : x k m (fs.map Formula.fact ++ g) := by
  apply cx
  intro R J l n d c test
  have result := Derives.dropFacts (fs.map (Equational.Fact.substitute n.terms))
    (test.here (nx m n g member))
  simpa only [Action.contextAppend, Action.factContext, List.append_assoc] using result

/-- The matching contraction law is also intrinsic to saturation. Only the
    fact prefix is shared; the remaining linear context occurs once. -/
theorem Closed.contractFacts {x : Predicate h} (cx : Closed x) (nx : Natural x)
    {Q H} {k : History S N Q H} {m : Action h k} (fs : List (Equational.Fact S N H))
    {g} (member : x k m (fs.map Formula.fact ++ fs.map Formula.fact ++ g)) :
    x k m (fs.map Formula.fact ++ g) := by
  apply cx
  intro R J l n d c test
  have result := test.here (nx m n _ member)
  simp only [Action.contextAppend, Action.factContext, List.append_assoc] at result
  have contracted := Derives.contractFacts (fs.map (Equational.Fact.substitute n.terms))
    (g := n.context g ++ d) (by simpa only [List.append_assoc] using result)
  simpa only [Action.contextAppend, Action.factContext, List.append_assoc] using contracted

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
