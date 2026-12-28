import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Complete
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutElimination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate

/-- The checked cut theorem and certificate coverage give existence only.
    This theorem is deliberately not an executable cut elimination function. -/
theorem Tree.cutFreeExists {S N P G h g c}
    (p : Tree (S := S) (N := N) .full (P := P) (G := G) h g c) (ok : p.check = true) :
    Exists fun q : Tree .free h g c => q.check = true /\ q.hasCut = false := by
  let .intro q hq := complete (cutElimination (p.sound ok))
  exact .intro q (.intro hq (q.freeHasNoCut hq))

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
