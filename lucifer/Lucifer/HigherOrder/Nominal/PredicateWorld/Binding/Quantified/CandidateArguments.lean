import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateRenaming
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.ActionArguments

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}
namespace Assignment
variable {P G Q H R J} {k : History S N Q H} {l : History S N R J}

def arguments (K : List (Ty S.arity)) (e : Assignment k P G) : Assignment (Binding.History.arguments K k) P (K ++ G) where
  terms := underArguments K e.terms
  predicates := Replacement.mapTerms e.predicates (captureArguments K H)
  values := Valuation.transport (Action.dropArguments k K) e.values
  respectful := fun i => RespectsArguments.reindex (e.respectful i) (Action.dropArguments k K)

theorem argumentsTransport (K : List (Ty S.arity)) (e : Assignment k P G) (m : Action k l) :
    (e.arguments K).transport (m.liftArguments K) = (e.transport m).arguments K := by
  apply ext
  . exact underComposition K e.terms m.terms
  . change @Eq (Replacement S N P R (K ++ J))
      (Replacement.compose (Replacement.mapTerms e.predicates (captureArguments K H)) (underArguments K m.terms)
        (Replacement.mapTerms m.predicates (captureArguments K J)))
      (Replacement.mapTerms (Replacement.compose e.predicates m.terms m.predicates) (captureArguments K J))
    rw [Replacement.composeBind, Replacement.mapTermsComposition, captureUnder,
      <- Replacement.mapTermsComposition, <- Replacement.bindMapTerms]
    rfl
  . change @Eq (Valuation (Binding.History.arguments K l) P)
      (Valuation.transport (m.liftArguments K) (Valuation.transport (Action.dropArguments k K) e.values))
      (Valuation.transport (Action.dropArguments l K) (Valuation.transport m e.values))
    rw [Valuation.transportComposition, Valuation.transportComposition, Action.dropLift]

theorem argumentsOpen {K} (e : Assignment k P G) (args : Substitution S K G) :
    (e.arguments K).transport (Action.arguments k (composeSubstitution args e.terms)) =
      e.restrictTerms (appendSubstitution args (identitySubstitution G)) := by
  apply ext
  . change @Eq (Substitution S (K ++ G) H)
      (composeSubstitution (underArguments K e.terms) (appendSubstitution (composeSubstitution args e.terms) (identitySubstitution H)))
      (composeSubstitution (appendSubstitution args (identitySubstitution G)) e.terms)
    rw [underAppend, Inductive.Positive.argsIdentity, appendComposition]
    rfl
  . change @Eq (Replacement S N P Q H)
      (Replacement.compose (Replacement.mapTerms e.predicates (captureArguments K H))
        (appendSubstitution (composeSubstitution args e.terms) (identitySubstitution H)) (Replacement.identity Q H)) _
    rw [Replacement.composeBind, Replacement.bindRightIdentity, Replacement.mapTermsComposition,
      captureOpen, Replacement.mapTermsIdentity]
    rfl
  . change @Eq (Valuation k P)
      (Valuation.transport (Action.arguments k (composeSubstitution args e.terms)) (Valuation.transport (Action.dropArguments k K) e.values)) e.values
    rw [Valuation.transportComposition, Action.dropOpen, Valuation.transportIdentity]

theorem argumentsTerm {s} (K : List (Ty S.arity)) (e : Assignment k P G) (t : Term S H s) :
    ((e.term t).arguments K).restrictTerms (underArguments K (weakeningSubstitution s)) = e.arguments K := by
  apply ext
  . change @Eq (Substitution S (K ++ G) (K ++ H))
      (composeSubstitution (underArguments K (weakeningSubstitution s)) (underArguments K (Scoped.History.assign t e.terms))) _
    rw [underComposition]
    rfl
  . rfl
  . rfl

theorem argumentsPredicate {K J} (e : Assignment k P G) (p : Parameter k J) :
    ((e.predicate p).arguments K).restrictPredicates (fun i => .there i) = e.arguments K := rfl

theorem argumentsRepresented (K : List (Ty S.arity)) {e : Assignment k P G} (he : e.Represented) :
    (e.arguments K).Represented := by
  intro J i
  have r := (he i).reindex ((Action.dropArguments k K).liftArguments J)
  change Represents (((e.predicates i).substitute (underArguments J (captureArguments K H))).replace
    (Replacement.mapTerms (Replacement.identity Q (K ++ H)) (captureArguments J (K ++ H)))) _ at r
  rw [Replacement.identityMapTerms, Formula.replaceIdentity] at r
  exact r
theorem argumentsRestrictTerms {D} (K : List (Ty S.arity)) (sigma : Substitution S D G) (e : Assignment k P G) :
    (e.arguments K).restrictTerms (underArguments K sigma) = (e.restrictTerms sigma).arguments K := by
  apply ext
  . exact underComposition K sigma e.terms
  . rfl
  . rfl

theorem freshWeaken {s} (allowed : List.Mem s N) (e : Assignment k P G) :
    (e.fresh s allowed).restrictTerms (weakeningSubstitution s) = e.transport (Action.ofMap (.dropFresh k s allowed)) := by
  apply ext
  . exact weakenLift s e.terms
  . change @Eq (Replacement S N P Q (s :: H)) (Replacement.mapTerms e.predicates (weakeningSubstitution s))
      (Replacement.compose e.predicates (weakeningSubstitution s) (Replacement.identity Q (s :: H)))
    rw [Replacement.composeBind, Replacement.bindRightIdentity]
  . rfl

end Assignment

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
