import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Check
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Soundness

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate

/-- The resource guarantee inherits exactly the existing model and legal
    environment hypotheses. The executable checker does not import them. -/
theorem Tree.valid {S N m P G h g c}
    (p : Tree (S := S) (N := N) m (P := P) (G := G) h g c) (ok : p.check = true) :
    Valid h g c := soundness (p.sound ok)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
