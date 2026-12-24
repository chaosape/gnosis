import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Transport

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
variable {S : Signature} {N : List (Ty S.arity)}

theorem assignPredicateApply {P G K} (h : History S N P G) (value : Formula S N P (K ++ G))
    (a : Formula S N (K :: P) G) :
    (WorldMap.assignPredicate value (.identity h)).apply a = a.instantiatePredicate value := by
  change (a.substitute (Lucifer.HigherOrder.Quantified.identitySubstitution G)).replace (Replacement.cons value (Replacement.identity P G)) = _
  rw [Formula.substituteIdentity]
  rfl

theorem instantiateWeakenedContext {P G K} (g : Context S N P G) (value : Formula S N P (K ++ G)) :
    (weakenPredicate K g).map (fun a => a.instantiatePredicate value) = g := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    simp only [weakenPredicate, List.map_cons, Formula.instantiatePredicateWeaken] at *
    rw [ih]

/-- The actual derivation-substitution theorem needed by the universal
    principal cut reduction, with unchanged proof mode and resource context. -/
theorem universalInstance {mode : Mode} {P G K} {h : History S N P G} {g : Context S N P G}
    {a : Formula S N (K :: P) G} (p : Derives mode (.predicate K h) (weakenPredicate K g) a)
    (value : Formula S N P (K ++ G)) : Derives mode h g (a.instantiatePredicate value) := by
  have result := p.substitute (.assignPredicate value (.identity h))
  simp only [mapContext, assignPredicateApply] at result
  rw [funext (assignPredicateApply h value), instantiateWeakenedContext] at result
  exact result

/-- The existential principal cut reduction specializes its eigenpredicate
    consumer. This is not the subsequent cut-admissibility step. -/
theorem existentialInstance {mode : Mode} {P G K} {h : History S N P G} {g : Context S N P G}
    {a : Formula S N (K :: P) G} {c : Formula S N P G}
    (p : Derives mode (.predicate K h) (a :: weakenPredicate K g) (c.rename (fun i => .there i)))
    (value : Formula S N P (K ++ G)) : Derives mode h (a.instantiatePredicate value :: g) c := by
  have result := p.substitute (.assignPredicate value (.identity h))
  simp only [mapContext, List.map_cons, assignPredicateApply, Formula.instantiatePredicateWeaken] at result
  rw [funext (assignPredicateApply h value), instantiateWeakenedContext] at result
  exact result

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
