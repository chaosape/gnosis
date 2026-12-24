import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateGeneric
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateFacts

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
variable {S : Signature} {N : List (Ty S.arity)}

-- Use ordinary constructor elimination. The sparse case dispatcher in the
-- pinned Lean version brings Classical.choice through Nat.bitwise recursion.
set_option backward.match.sparseCases false in
def interpretation {P G} : Formula S N P G -> Expression S N P G
  | .fixed .one => Expression.unit
  | .fixed .top => Expression.greatest
  | .fixed .zero => Expression.bottom
  | .fixed (.equal t u) => Expression.fact (.equal t u)
  | .fixed (.fresh _ allowed n v) => Expression.fact (.fresh allowed n v)
  | .fixed a => Expression.atom (.fixed a)
  | .pred i args => Expression.slot i args
  | .tensor a b => (interpretation a).tensor (interpretation b)
  | .lolli a b => (interpretation a).lolli (interpretation b)
  | .conj a b => (interpretation a).conj (interpretation b)
  | .plus a b => (interpretation a).plus (interpretation b)
  | .bang a => (interpretation a).bang
  | .all _ a => (interpretation a).all
  | .ex _ a => (interpretation a).ex
  | .nabla s allowed a => (interpretation a).nabla s allowed
  | .allPred _ a => (interpretation a).allPred
  | .exPred _ a => (interpretation a).exPred

theorem interpretationFact {P G} (f : Equational.Fact S N G) :
    interpretation (Formula.fact (P := P) f) = Expression.fact f := by
  cases f <;> rfl

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
