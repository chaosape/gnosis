import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Transport

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Quantified (weakeningSubstitution identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

def Tree.enterOrdinary {mode P G} {h : History S N P G} {g c}
    (p : Tree mode h g c) (s : Ty S.arity) :
    TransportResult mode (.ordinary s h) (weakenTerm s g)
      (c.substitute (weakeningSubstitution s)) p.check p.hasCut := by
  have law : (WorldMap.dropOrdinary h s).apply = Formula.substitute (weakeningSubstitution s) :=
    funext (fun a => Formula.replaceIdentity (a.substitute (weakeningSubstitution s)))
  refine (p.transport (.dropOrdinary h s)).reindex ?_ ?_ rfl rfl
  all_goals simp only [mapContext, law, weakenTerm]

def Tree.enterFresh {mode P G} {h : History S N P G} {g c}
    (p : Tree mode h g c) (s : Ty S.arity) (allowed : List.Mem s N) :
    TransportResult mode (.fresh s allowed h) (weakenTerm s g)
      (c.substitute (weakeningSubstitution s)) p.check p.hasCut := by
  have law : (WorldMap.dropFresh h s allowed).apply = Formula.substitute (weakeningSubstitution s) :=
    funext (fun a => Formula.replaceIdentity (a.substitute (weakeningSubstitution s)))
  refine (p.transport (.dropFresh h s allowed)).reindex ?_ ?_ rfl rfl
  all_goals simp only [mapContext, law, weakenTerm]

theorem dropPredicateApply {P G} (h : History S N P G) (K : List (Ty S.arity))
    (a : Formula S N P G) :
    (WorldMap.dropPredicate h K).apply a = a.rename (fun i => .there i) := by
  change (a.substitute (identitySubstitution G)).replace _ = _
  rw [Formula.substituteIdentity]
  have labels : @Eq (Replacement S N P (K :: P) G)
      (WorldMap.dropPredicate h K).predicates
      (Replacement.rename (fun i => .there i) (Replacement.identity P G)) := by
    funext J i
    rfl
  rw [labels, <- Formula.replaceRename, Formula.replaceIdentity]

def Tree.enterPredicate {mode P G} {h : History S N P G} {g c}
    (p : Tree mode h g c) (K : List (Ty S.arity)) :
    TransportResult mode (.predicate K h) (weakenPredicate K g)
      (c.rename (fun i => .there i)) p.check p.hasCut := by
  refine (p.transport (.dropPredicate h K)).reindex ?_ ?_ rfl rfl
  all_goals simp only [mapContext, funext (dropPredicateApply h K), weakenPredicate]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
