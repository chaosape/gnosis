import Lucifer.HigherOrder.Nominal.Equational.Conservativity
import Lucifer.HigherOrder.Nominal.Equational.Supported

namespace Lucifer.HigherOrder.Nominal.Equational
variable {S : Signature} {N : List (Ty S.arity)}

theorem resourceDistribution {G} (w : World S N G) (A B C : Scoped.Formula S N G) :
    Valid w [.conj A (.plus B C)] (.plus (.conj A B) (.conj A C)) := by
  intro M env legal r input
  rw [Scoped.interpContextSingleton] at input
  exact input.2.elim (fun b => .inl (.intro input.1 b)) (fun c => .inr (.intro input.1 c))

theorem cofiniteResourceIncomplete :
    Not (forall {G} (hist : Scoped.History S N G) (Gamma : Scoped.Context S N G) (C : Scoped.Formula S N G),
      Valid (World.base hist) Gamma C -> Provable (World.base hist) Gamma C) := by
  intro complete
  apply Lucifer.noDistribution
  apply (propositionalConservative (S := S) (N := N) .empty _ _).mp
  apply complete
  exact resourceDistribution _ _ _ _

/-- Restricting to finitely supported predicates does not remove the
    pointwise additive-distribution counterexample. -/
theorem supportedResourceIncomplete :
    Not (forall {G} (hist : Scoped.History S N G) (Gamma : Scoped.Context S N G) (C : Scoped.Formula S N G),
      (forall (M : Scoped.SupportedModel S N) (env : Environment M.toModel G),
        World.Legal M.toScopedModel (World.base hist) env -> forall r,
        Scoped.interpContext M.forget Gamma env r -> Scoped.interp M.forget C env r) ->
      Provable (World.base hist) Gamma C) := by
  intro complete
  apply cofiniteResourceIncomplete (S := S) (N := N)
  intro G hist Gamma C valid
  exact complete hist Gamma C (fun M => valid M.forget)

end Lucifer.HigherOrder.Nominal.Equational
