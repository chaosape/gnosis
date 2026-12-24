import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.ActionScope

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Lucifer.HigherOrder.Quantified (weakeningSubstitution liftSubstitution composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

def Action.liftFresh {P Q G H} {h : History S N P G} {k : History S N Q H}
    (s : Ty S.arity) (allowed : List.Mem s N) (m : Action h k) : Action (.fresh s allowed h) (.fresh s allowed k) where
  terms := liftSubstitution s m.terms
  predicates := Replacement.mapTerms m.predicates (weakeningSubstitution s)
  represented := by
    let .intro w (.intro ht hp) := m.represented
    refine .intro (.liftFresh s allowed w) ?_
    rw [ht, hp]
    exact .intro rfl rfl

theorem Action.freshSquare {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : Action h k) (s : Ty S.arity) (allowed : List.Mem s N) :
    (Action.ofMap (.dropFresh h s allowed)).compose (m.liftFresh s allowed) =
      m.compose (Action.ofMap (.dropFresh k s allowed)) := by
  apply Action.ext
  . exact weakenLift s m.terms
  . change @Eq (Replacement S N P Q (s :: H))
      (Replacement.compose (Replacement.identity P (s :: G)) (liftSubstitution s m.terms)
        (Replacement.mapTerms m.predicates (weakeningSubstitution s)))
      (Replacement.compose m.predicates (weakeningSubstitution s) (Replacement.identity Q (s :: H)))
    rw [Replacement.composeBind, Replacement.identityMapTerms, Replacement.bindLeftIdentity,
      Replacement.composeBind, Replacement.bindRightIdentity]

theorem Action.freshApply {P G} (h : History S N P G) (s : Ty S.arity) (allowed : List.Mem s N) (a : Formula S N P G) :
    (Action.ofMap (.dropFresh h s allowed)).apply a = a.substitute (weakeningSubstitution s) := by
  change (a.substitute (weakeningSubstitution s)).replace (Replacement.identity P (s :: G)) = _
  exact Formula.replaceIdentity _

theorem Action.freshContext {P G} (h : History S N P G) (s : Ty S.arity) (allowed : List.Mem s N) (g : Context S N P G) :
    (Action.ofMap (.dropFresh h s allowed)).context g = weakenTerm s g := by
  unfold Action.context weakenTerm
  rw [funext (Action.freshApply h s allowed)]

theorem Action.liftFreshApply {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : Action h k) (s : Ty S.arity) (allowed : List.Mem s N) (a : Formula S N P G) :
    (m.liftFresh s allowed).apply (a.substitute (weakeningSubstitution s)) =
      (m.apply a).substitute (weakeningSubstitution s) := by
  change ((a.substitute (weakeningSubstitution s)).substitute (liftSubstitution s m.terms)).replace
    (Replacement.mapTerms m.predicates (weakeningSubstitution s)) = _
  rw [Formula.substituteComposition, weakenLift, <- Formula.substituteComposition, <- Formula.replaceSubstitute]
  rfl

theorem Action.liftFreshContext {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : Action h k) (s : Ty S.arity) (allowed : List.Mem s N) (g : Context S N P G) :
    (m.liftFresh s allowed).context (weakenTerm s g) = weakenTerm s (m.context g) := by
  simp only [Action.context, weakenTerm, List.map_map, Function.comp_def, Action.liftFreshApply]

theorem Action.applyNabla {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : Action h k) (s : Ty S.arity) (allowed : List.Mem s N) (a : Formula S N P (s :: G)) :
    m.apply (.nabla s allowed a) = .nabla s allowed ((m.liftFresh s allowed).apply a) := rfl
end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
