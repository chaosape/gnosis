import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Obligations
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.System
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Soundness
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Cut

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}


theorem normalizeObligations (F : System S N P) (invariants : Assignment S N P)
    (proofs : Obligations .full F invariants) : Obligations .free F invariants := fun i => cutElimination (proofs i)

theorem obligationsIffCutFree (F : System S N P) (invariants : Assignment S N P) :
    Obligations .full F invariants <-> Obligations .free F invariants :=
  .intro (normalizeObligations F invariants) (fun p {_K} i => (p i).ofCutFree .full)

/-- Independent soundness of the mutual induction obligations. This concludes
    a semantic invariant, not a new kernel sequent containing family calls. -/
theorem System.proofInduction {mode : Mode} (F : System S N P) (invariants : Assignment S N P)
    (proofs : Obligations mode F invariants) (M : Scoped.SupportedModel S N) :
    Below M (F.meaning M) (formulaValuation M invariants) := by
  apply F.induction M
  intro K i env r input
  rw [Template.interpInstantiate] at input
  change ((Formula.meaning M (invariants i)).toFun env).predicate.toFun r
  rw [Kernel.agreement]
  apply Kernel.soundness (proofs i) M env (parameterLegal M.toScopedModel env) r
  rw [interpContextSingleton]
  exact input

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family
