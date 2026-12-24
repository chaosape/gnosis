import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.CutFree
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.FactWorld

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic
variable {S : Signature} {N : List (Ty S.arity)} {P G}

/-- A pure fact prefix constrains algebraic entailment without turning an
    arbitrary linear resource into a reusable assumption. -/
def SideValid (w : AssumedFacts.World S N P G) (g : Context S N P G) (c : Formula S N P G) : Prop :=
  forall M : Model S N, (M.fiber w.history).le
    ((M.fiber w.history).mul (M.toBase.context w.history (w.facts.map Formula.fact)) (M.toBase.context w.history g))
    (M.toBase.interp w.history c)

theorem sideValid_iff (w : AssumedFacts.World S N P G) (g : Context S N P G) (c : Formula S N P G) :
    SideValid w g c <-> Valid w.history (w.facts.map Formula.fact ++ g) c := by
  simp only [SideValid, Valid, Base.Valid, Base.append]

theorem sideCompleteness (w : AssumedFacts.World S N P G) (g : Context S N P G) (c : Formula S N P G) :
    SideValid w g c <-> AssumedFacts.CutFree w g c := (sideValid_iff w g c).trans valid_iff_cutFree

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic
