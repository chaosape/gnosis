import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Reduction

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Localizing producer rewriting at cuts makes every cut-free subtree a
    literal fixed point of a sweep. No acceptance assumption is required. -/
theorem Tree.sweepCutFree {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (no : p.hasCut = false) : p.sweep.val = p := by
  induction p <;> simp_all only [Tree.hasCut, Bool.or_eq_false_iff, Bool.true_eq_false, Tree.sweep]

/-- Since cut-free trees are fixed points, one can reason about bounded runs
    as uniform iteration even though the implementation stops early. -/
theorem Tree.reduceSuccessor {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (fuel : Nat) :
    (p.reduce (fuel + 1)).val = (p.sweep.val.reduce fuel).val := by
  by_cases no : p.hasCut = false
  . rw [Tree.reduce, ite_eq_left no, p.sweepCutFree no, p.reduceCutFree fuel no]
  . rw [Tree.reduce, ite_eq_right no]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
