import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateRepresentation

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

namespace Assignment
variable {P G D Q H R J} {k : History S N Q H} {l : History S N R J}

def restrictTerms (sigma : Substitution S G D) (e : Assignment k P D) : Assignment k P G where
  terms := composeSubstitution sigma e.terms
  predicates := e.predicates
  values := e.values
  respectful := e.respectful

theorem restrictTermsTransport (sigma : Substitution S G D) (e : Assignment k P D) (m : Action k l) :
    (e.transport m).restrictTerms sigma = (e.restrictTerms sigma).transport m := by
  apply ext
  . exact (Inductive.Positive.argsComposition sigma e.terms m.terms).symm
  . rfl
  . rfl

theorem restrictTermsTerm {s} (sigma : Substitution S G D) (e : Assignment k P D) (t : Term S H s) :
    (e.term t).restrictTerms (liftSubstitution s sigma) = (e.restrictTerms sigma).term t := by
  apply ext
  . funext u v
    cases v with
    | here => rfl
    | there v =>
      change subst (Scoped.History.assign t e.terms) (weaken s (sigma v)) = subst e.terms (sigma v)
      rw [weaken, substRename]
      rfl
  . rfl
  . rfl

theorem restrictTermsPredicate {K} (sigma : Substitution S G D) (e : Assignment k P D) (p : Parameter k K) :
    (e.predicate p).restrictTerms sigma = (e.restrictTerms sigma).predicate p := rfl

theorem applyRestrictTerms (sigma : Substitution S G D) (e : Assignment k P D) (a : Formula S N P G) :
    e.apply (a.substitute sigma) = (e.restrictTerms sigma).apply a := by
  unfold apply restrictTerms
  rw [Formula.substituteComposition]
theorem restrictTermsFresh {s} (allowed : List.Mem s N) (sigma : Substitution S G D) (e : Assignment k P D) :
    (e.fresh s allowed).restrictTerms (liftSubstitution s sigma) = (e.restrictTerms sigma).fresh s allowed := by
  apply ext
  . exact Scoped.liftComposition sigma e.terms s
  . rfl
  . rfl

end Assignment

theorem interpretationSubstitute {P G} (a : Formula S N P G) {D} (sigma : Substitution S G D)
    {Q H} {k : History S N Q H} (e : Assignment k P D) :
    (interpretation (a.substitute sigma)).eval e = (interpretation a).eval (e.restrictTerms sigma) := by
  induction a generalizing D Q H with
  | fixed a =>
    have labels := Assignment.applyRestrictTerms @sigma e (.fixed a)
    cases a with
    | equal t u => exact congrArg factCandidate (Equational.Fact.substituteComposition sigma e.terms (.equal t u))
    | fresh s allowed n v => exact congrArg factCandidate (Equational.Fact.substituteComposition sigma e.terms (.fresh allowed n v))
    | _ => first | rfl | exact congrArg proofCandidate labels
  | pred i args =>
    change (e.values i).reindex (Action.arguments k (composeSubstitution (composeSubstitution args sigma) e.terms)) =
      (e.values i).reindex (Action.arguments k (composeSubstitution args (composeSubstitution sigma e.terms)))
    rw [Inductive.Positive.argsComposition]
  | tensor a b ha hb => exact congr (congrArg Saturated.tensor (ha sigma e)) (hb sigma e)
  | lolli a b ha hb => exact congr (congrArg Saturated.lolli (ha sigma e)) (hb sigma e)
  | conj a b ha hb => exact congr (congrArg Saturated.conj (ha sigma e)) (hb sigma e)
  | plus a b ha hb => exact congr (congrArg Saturated.plus (ha sigma e)) (hb sigma e)
  | bang a ha => exact congrArg Saturated.bang (ha sigma e)
  | all s a ha =>
    apply Saturated.ext
    funext R J l m g
    simp only [Formula.substitute, interpretation, Expression.all, Family.universal, every,
      Expression.termFamily, termIndices, ha, Assignment.restrictTermsTerm, Assignment.restrictTermsTransport]
  | ex s a ha =>
    apply Saturated.ext
    change @Eq (Predicate k) (close (some _)) (close (some _))
    apply congrArg (fun x : Predicate k => @close S N Q H k x)
    funext R J l m g
    simp only [some, Expression.termFamily, termIndices, ha, Assignment.restrictTermsTerm, Assignment.restrictTermsTransport]
  | nabla s allowed a ha =>
    apply Saturated.ext
    change @Eq (Predicate k) (close (block s allowed _ e)) (close (block s allowed _ (e.restrictTerms sigma)))
    apply congrArg (fun x : Predicate k => @close S N Q H k x)
    funext R J l m g
    simp only [block, ha, Assignment.restrictTermsFresh, Assignment.restrictTermsTransport]
  | allPred K a ha =>
    apply Saturated.ext
    funext R J l m g
    simp only [Formula.substitute, interpretation, Expression.allPred, Family.universal, every,
      Expression.predicateFamily, predicateIndices, ha, Assignment.restrictTermsPredicate, Assignment.restrictTermsTransport]
  | exPred K a ha =>
    apply Saturated.ext
    change @Eq (Predicate k) (close (some _)) (close (some _))
    apply congrArg (fun x : Predicate k => @close S N Q H k x)
    funext R J l m g
    simp only [some, Expression.predicateFamily, predicateIndices, ha, Assignment.restrictTermsPredicate, Assignment.restrictTermsTransport]

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
