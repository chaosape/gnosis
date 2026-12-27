import Logic.HigherOrder.Nominal.Quantified.Supported
import Logic.HigherOrder.Quantified.Indexed.Separation

namespace Logic.HigherOrder.Nominal.Quantified

/-- Restricting arrows to supported functions does not remove the
    distributivity valid in pointwise predicate models. -/
theorem resourceDistribution {S : Signature} {p : Ty S.arity} {G : List (Ty S.arity)}
    (A B C : Logic.HigherOrder.Quantified.Formula S p G) :
    Valid [.conj A (.plus B C)] (.plus (.conj A B) (.conj A C)) := by
  intro M env r h
  rw [interpContextSingleton] at h
  exact h.2.elim (fun b => .inl (.intro h.1 b)) (fun c => .inr (.intro h.1 c))

theorem resourceIncomplete :
    Not (forall {G} (D : Logic.HigherOrder.Quantified.Context Examples.signature Examples.nat G)
      (C : Logic.HigherOrder.Quantified.Formula Examples.signature Examples.nat G),
      Valid D C -> Logic.HigherOrder.Quantified.Provable D C) := by
  intro complete
  exact Logic.HigherOrder.Quantified.Indexed.noDistribution
    (complete _ _ (resourceDistribution _ _ _))

theorem supportedResourceIncomplete :
    Not (forall {G} (D : Logic.HigherOrder.Quantified.Context Examples.signature Examples.nat G)
      (C : Logic.HigherOrder.Quantified.Formula Examples.signature Examples.nat G),
      (forall (M : SupportedInterpretation Examples.signature Examples.nat)
        (env : Environment M.terms G) r, interpContext M.forget D env r -> interp M.forget C env r) ->
      Logic.HigherOrder.Quantified.Provable D C) := by
  intro complete
  exact Logic.HigherOrder.Quantified.Indexed.noDistribution
    (complete _ _ (fun M => resourceDistribution _ _ _ M.forget))

end Logic.HigherOrder.Nominal.Quantified
