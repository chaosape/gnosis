import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Transport

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

theorem termAssignmentApply {P G s} (h : History S N P G) (t : Term S G s)
    (a : Formula S N P (s :: G)) :
    (WorldMap.assignTerm t (.identity h)).apply a = a.instantiateTerm t :=
  Formula.replaceIdentity _

theorem predicateAssignmentApply {P G K} (h : History S N P G) (v : Formula S N P (K ++ G))
    (a : Formula S N (K :: P) G) :
    (WorldMap.assignPredicate v (.identity h)).apply a = a.instantiatePredicate v := by
  change (a.substitute (Logic.HigherOrder.Quantified.identitySubstitution G)).replace (Replacement.single v) = _
  rw [Formula.substituteIdentity]
  rfl

theorem termInstanceContext {P G s} (g : Context S N P G) (t : Term S G s) :
    (weakenTerm s g).map (fun a => a.instantiateTerm t) = g := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    simp only [weakenTerm, List.map_cons, Formula.instantiateTermWeaken] at *
    rw [ih]

theorem predicateInstanceContext {P G K} (g : Context S N P G) (v : Formula S N P (K ++ G)) :
    (weakenPredicate K g).map (fun a => a.instantiatePredicate v) = g := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    simp only [weakenPredicate, List.map_cons, Formula.instantiatePredicateWeaken] at *
    rw [ih]

/-- The producer-side substitution required by the universal term cut. -/
def Tree.universalTermInstance {mode P G s} {h : History S N P G} {g : Context S N P G}
    {a : Formula S N P (s :: G)} (p : Tree mode (.ordinary s h) (weakenTerm s g) a)
    (t : Term S G s) : TransportResult mode h g (a.instantiateTerm t) p.check p.hasCut := by
  refine (p.transport (.assignTerm t (.identity h))).reindex ?_ ?_ rfl rfl
  all_goals simp only [mapContext, termAssignmentApply] <;> first | rfl | rw [funext (termAssignmentApply h t), termInstanceContext]

/-- The consumer-side substitution required by the existential term cut. -/
def Tree.existentialTermInstance {mode P G s} {h : History S N P G} {g : Context S N P G}
    {a : Formula S N P (s :: G)} {c : Formula S N P G}
    (p : Tree mode (.ordinary s h) (a :: weakenTerm s g)
      (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
    (t : Term S G s) : TransportResult mode h (a.instantiateTerm t :: g) c p.check p.hasCut := by
  refine (p.transport (.assignTerm t (.identity h))).reindex ?_ ?_ rfl rfl
  all_goals simp only [mapContext, List.map_cons, termAssignmentApply, Formula.instantiateTermWeaken] <;> first | rfl | rw [funext (termAssignmentApply h t), termInstanceContext]

/-- Arbitrary open predicate witnesses are executable input, including
    witnesses with captured terms and further predicate binders. -/
def Tree.universalPredicateInstance {mode P G K} {h : History S N P G} {g : Context S N P G}
    {a : Formula S N (K :: P) G} (p : Tree mode (.predicate K h) (weakenPredicate K g) a)
    (v : Formula S N P (K ++ G)) : TransportResult mode h g (a.instantiatePredicate v) p.check p.hasCut := by
  refine (p.transport (.assignPredicate v (.identity h))).reindex ?_ ?_ rfl rfl
  all_goals simp only [mapContext, predicateAssignmentApply] <;> first | rfl | rw [funext (predicateAssignmentApply h v), predicateInstanceContext]

def Tree.existentialPredicateInstance {mode P G K} {h : History S N P G} {g : Context S N P G}
    {a : Formula S N (K :: P) G} {c : Formula S N P G}
    (p : Tree mode (.predicate K h) (a :: weakenPredicate K g) (c.rename (fun i => .there i)))
    (v : Formula S N P (K ++ G)) : TransportResult mode h (a.instantiatePredicate v :: g) c p.check p.hasCut := by
  refine (p.transport (.assignPredicate v (.identity h))).reindex ?_ ?_ rfl rfl
  all_goals simp only [mapContext, List.map_cons, predicateAssignmentApply, Formula.instantiatePredicateWeaken] <;> first | rfl | rw [funext (predicateAssignmentApply h v), predicateInstanceContext]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
