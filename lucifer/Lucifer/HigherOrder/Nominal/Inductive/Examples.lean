import Lucifer.HigherOrder.Nominal.Inductive.Invariant

namespace Lucifer.HigherOrder.Nominal.Inductive
variable {S : Signature} {N K : List (Ty S.arity)}

/-- Recursive reuse of a seed does not create extra resources. -/
def seedBody (Q : Scoped.Formula S N K) : Body S N K K :=
  .plus (.fixed Q) (.recur (Quantified.identitySubstitution K))

theorem seedInvariant (Q : Scoped.Formula S N K) : Entails ((seedBody Q).fill Q) Q := by
  simp only [seedBody, Body.fill, Scoped.substituteFormulaIdentity]
  exact .plusL .id .id

theorem seedLeast (Q : Scoped.Formula S N K) (M : Scoped.SupportedModel S N)
    (env : Environment M.toModel K) (r : M.resources.pcm.Resource) :
    (((seedBody Q).least M).toFun env).predicate.toFun r <-> Scoped.interp M.forget Q env r := by
  constructor
  . exact (seedBody Q).invariantSound Q (seedInvariant Q) M env r
  . intro h
    apply M.action.relationLeastFold _ _ ((seedBody Q).operatorMonotone M)
    rw [Body.operatorAgreement]
    exact .inl h

/-- A recursive call without a constructor or seed has the empty least
    interpretation, even though it has many non-least fixed points. -/
theorem pureRecursionEmpty (M : Scoped.SupportedModel S N) (env : Environment M.toModel K)
    (r : M.resources.pcm.Resource) :
    Not ((((Body.recur (Quantified.identitySubstitution K) : Body S N K K).least M).toFun env).predicate.toFun r) := by
  intro h
  apply (Body.recur (Quantified.identitySubstitution K) : Body S N K K).invariantSound .zero _ M env r h
  simp only [Body.fill, Scoped.substituteFormula]
  exact .id

end Lucifer.HigherOrder.Nominal.Inductive
