import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.FactWorld
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Soundness

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.AssumedFacts
open Inductive.Kernel.Predicate (Valuation)
variable {S : Signature} {N : List (Ty S.arity)}

def Valid {P G} (w : World S N P G) (g : Context S N P G) (c : Formula S N P G) : Prop :=
  forall (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G),
    Legal M w.history rho env -> (forall f, List.Mem f w.facts -> f.Holds M.toScopedModel env) ->
    forall r, interpContext M rho g env r -> interp M rho c env r

theorem factsAtUnit {P G} (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (fs : List (Equational.Fact S N G))
    (truth : forall f, List.Mem f fs -> f.Holds M.toScopedModel env) :
    interpContext M rho (fs.map Formula.fact) env M.resources.pcm.unit := by
  induction fs with
  | nil => exact M.resources.empty
  | cons f fs ih =>
    exact M.resources.pcm.starIntro ((M.resources.pcm.leftId _ _).mpr rfl)
      ((factMeaning M rho env f _).mpr (.intro M.resources.empty (truth f (.head _))))
      (ih (fun a member => truth a (.tail _ member)))

/-- Independent conditional soundness: the side facts are mathematical
    assumptions, while the linear context is interpreted at the input resource.
    This module imports neither the candidate proof nor its cut theorem. -/
theorem soundness {mode : Mode} {P G} {w : World S N P G} {g c} (p : Derives mode w g c) : Valid w g c := by
  intro M rho env legal facts r input
  apply Quantified.soundness p M rho env legal r
  rw [interpContextAppend]
  exact M.resources.pcm.starIntro ((M.resources.pcm.leftId r r).mpr rfl)
    (factsAtUnit M rho env w.facts facts) input

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.AssumedFacts
