import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Soundness
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Canonical

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic
variable {S : Signature} {N : List (Ty S.arity)} {P G}
variable {h : History S N P G} {g : Context S N P G} {c : Formula S N P G}

/-- Completeness for the mixed-history linear doctrines defined in Model.
    The model class itself contains no logical derivability premise. -/
theorem completeness (v : Valid h g c) : Provable h g c :=
  Canonical.reflects (v (Canonical.model S N))

theorem valid_iff_provable : Valid h g c <-> Provable h g c := .intro completeness soundness

/-- Every unprovable sequent has a particular algebraic countermodel, including
    sequents containing predicate binders and encoded signed fixed points. -/
theorem countermodel (unprovable : Not (Provable h g c)) :
    Not ((Canonical.model S N).toBase.Valid h g c) := fun v => unprovable (Canonical.reflects v)

theorem existsCountermodel (unprovable : Not (Provable h g c)) :
    exists M : Model S N, Not (M.toBase.Valid h g c) := .intro (Canonical.model S N) (countermodel unprovable)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic
