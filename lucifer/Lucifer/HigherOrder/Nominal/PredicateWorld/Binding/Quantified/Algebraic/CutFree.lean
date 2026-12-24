import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Completeness
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutElimination

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic
variable {S : Signature} {N : List (Ty S.arity)} {P G}
variable {h : History S N P G} {g : Context S N P G} {c : Formula S N P G}

/-- Cut-free completeness uses the existing candidate theorem only after
    the independent algebraic soundness/completeness equivalence. -/
theorem valid_iff_cutFree : Valid h g c <-> CutFree h g c :=
  .intro (fun v => cutElimination (completeness v)) soundness

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic
