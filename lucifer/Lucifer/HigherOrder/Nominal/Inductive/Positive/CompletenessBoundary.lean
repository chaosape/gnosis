import Lucifer.HigherOrder.Nominal.Inductive.Positive.Core
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Soundness
import Lucifer.HigherOrder.Nominal.Equational.CompletenessBoundary

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Equational
variable {S : Signature} {N : List (Ty S.arity)}

theorem resourceDistribution {G} (w : World S N G) (a b c : Formula S N G) :
    Valid w [.conj a (.plus b c)] (.plus (.conj a b) (.conj a c)) := by
  intro M env legal r input
  rw [interpContextSingleton] at input
  exact input.right.elim (fun hb => .inl (.intro input.left hb)) (fun hc => .inr (.intro input.left hc))

/-- Induction does not repair the known incompleteness of pointwise resource
    interpretations. An algebraic or Henkin generalization is still required. -/
theorem supportedResourceIncomplete :
    Not (forall {G} (hist : Scoped.History S N G) (g : Context S N G) (c : Formula S N G),
      Valid (World.base hist) g c -> Provable (World.base hist) g c) := by
  intro complete
  apply Lucifer.noDistribution
  apply (Equational.propositionalConservative (S := S) (N := N) .empty _ _).mp
  apply coreConservative.mp
  apply complete
  exact resourceDistribution _ _ _ _

/-- The originally rejected promotion sequent remains underivable even if
    its attempted proof uses the new inductive formulas internally. -/
theorem noBangFromWith (i : Nat) :
    Not (Provable (S := S) (N := N) (World.base .empty)
      [embed (Equational.embedPropositional (.conj .one (.atom i)))]
      (embed (Equational.embedPropositional (.bang (.atom i))))) := by
  intro p
  have old := (coreConservative (g := [Equational.embedPropositional (.conj .one (.atom i))])).mp p
  have prop := (Equational.propositionalConservative (S := S) (N := N) .empty
    [.conj .one (.atom i)] (.bang (.atom i))).mp old
  exact Lucifer.invalidBangFromWith i (Lucifer.resourceSoundness prop)

end Lucifer.HigherOrder.Nominal.Inductive.Positive
