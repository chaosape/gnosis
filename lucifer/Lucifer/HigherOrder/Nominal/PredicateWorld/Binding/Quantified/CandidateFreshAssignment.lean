import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateAssignment
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.ActionFresh

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates.Assignment
open Lucifer.HigherOrder.Quantified (weakeningSubstitution liftSubstitution composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G Q H R J} {k : History S N Q H} {l : History S N R J}

def fresh (s : Ty S.arity) (allowed : List.Mem s N) (e : Assignment k P G) :
    Assignment (.fresh s allowed k) P (s :: G) where
  terms := liftSubstitution s e.terms
  predicates := Replacement.mapTerms e.predicates (weakeningSubstitution s)
  values := Valuation.transport (Action.ofMap (.dropFresh k s allowed)) e.values
  respectful := fun i => RespectsArguments.reindex (e.respectful i) (Action.ofMap (.dropFresh k s allowed))

theorem freshTransport (s : Ty S.arity) (allowed : List.Mem s N) (e : Assignment k P G) (m : Action k l) :
    (e.fresh s allowed).transport (m.liftFresh s allowed) = (e.transport m).fresh s allowed := by
  apply ext
  . exact Scoped.liftComposition e.terms m.terms s
  . change @Eq (Replacement S N P R (s :: J))
      (Replacement.compose (Replacement.mapTerms e.predicates (weakeningSubstitution s)) (liftSubstitution s m.terms)
        (Replacement.mapTerms m.predicates (weakeningSubstitution s)))
      (Replacement.mapTerms (Replacement.compose e.predicates m.terms m.predicates) (weakeningSubstitution s))
    rw [Replacement.composeBind, Replacement.mapTermsComposition, weakenLift,
      <- Replacement.mapTermsComposition, <- Replacement.bindMapTerms]
    rfl
  . change @Eq (Valuation (.fresh s allowed l) P)
      (Valuation.transport (m.liftFresh s allowed) (Valuation.transport (Action.ofMap (.dropFresh k s allowed)) e.values))
      (Valuation.transport (Action.ofMap (.dropFresh l s allowed)) (Valuation.transport m e.values))
    rw [Valuation.transportComposition, Valuation.transportComposition, Action.freshSquare]

theorem freshAsTerm (s : Ty S.arity) (allowed : List.Mem s N) (e : Assignment k P G) :
    e.fresh s allowed = (e.transport (Action.ofMap (.dropFresh k s allowed))).term (.var .here) := by
  apply ext
  . funext u v
    cases v with
    | here => rfl
    | there v => exact (Lucifer.HigherOrder.Quantified.substituteByWeakening s (e.terms v)).symm
  . change @Eq (Replacement S N P Q (s :: H)) (Replacement.mapTerms e.predicates (weakeningSubstitution s))
      (Replacement.compose e.predicates (weakeningSubstitution s) (Replacement.identity Q (s :: H)))
    rw [Replacement.composeBind, Replacement.bindRightIdentity]
  . rfl

theorem applyNabla (s : Ty S.arity) (allowed : List.Mem s N) (e : Assignment k P G) (a : Formula S N P (s :: G)) :
    e.apply (.nabla s allowed a) = .nabla s allowed ((e.fresh s allowed).apply a) := rfl

theorem freshRepresented (s : Ty S.arity) (allowed : List.Mem s N) {e : Assignment k P G} (he : e.Represented) :
    (e.fresh s allowed).Represented := by
  intro K i
  have r := (he i).reindex ((Action.ofMap (.dropFresh k s allowed)).liftArguments K)
  change Represents (((e.predicates i).substitute (underArguments K (weakeningSubstitution s))).replace
    (Replacement.mapTerms (Replacement.identity Q (s :: H)) (captureArguments K (s :: H)))) _ at r
  rw [Replacement.identityMapTerms, Formula.replaceIdentity] at r
  exact r

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates.Assignment
