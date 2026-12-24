import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateCongruence

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

namespace Assignment
variable {P T G Q H R J} {k : History S N Q H} {l : History S N R J}

def replacement (r : Replacement S N P T G) (e : Assignment k T G) : Assignment k P G where
  terms := e.terms
  predicates := Replacement.compose r e.terms e.predicates
  values := fun i => (interpretation (r i)).eval (e.arguments _)
  respectful := fun i => interpretationRespectsArguments (r i) e

theorem replacementTransport (r : Replacement S N P T G) (e : Assignment k T G) (m : Action k l) :
    (e.transport m).replacement r = (e.replacement r).transport m := by
  apply ext
  . rfl
  . exact (Replacement.composeAssociative r e.terms e.predicates m.terms m.predicates).symm
  . funext K i
    change (interpretation (r i)).eval ((e.transport m).arguments K) = ((interpretation (r i)).eval (e.arguments K)).reindex (m.liftArguments K)
    rw [<- argumentsTransport, Expression.natural]

theorem replacementTerm {s} (r : Replacement S N P T G) (e : Assignment k T G) (t : Term S H s) :
    (e.term t).replacement (Replacement.mapTerms r (weakeningSubstitution s)) = (e.replacement r).term t := by
  apply ext
  . rfl
  . change @Eq (Replacement S N P Q H)
      (Replacement.compose (Replacement.mapTerms r (weakeningSubstitution s)) (Scoped.History.assign t e.terms) e.predicates)
      (Replacement.compose r e.terms e.predicates)
    rw [Replacement.composeBind, Replacement.mapTermsComposition]
    rfl
  . funext K i
    change (interpretation ((r i).substitute (underArguments K (weakeningSubstitution s)))).eval ((e.term t).arguments K) = _
    rw [interpretationSubstitute, argumentsTerm]
    rfl

theorem bindLiftCons {P T Q K G} (r : Replacement S N P T G) (value : Formula S N Q (K ++ G))
    (q : Replacement S N T Q G) :
    @Eq (Replacement S N (K :: P) Q G) (Replacement.bind (Replacement.lift K r) (Replacement.cons value q))
      (Replacement.cons value (Replacement.bind r q)) := by
  funext J i
  cases i with
  | here => exact value.openRaised
  | there i =>
    change ((r i).rename (fun i => .there i)).replace (Replacement.mapTerms (Replacement.cons value q) (captureArguments J G)) = _
    rw [Formula.renameReplace, Replacement.precomposeMapTerms]
    rfl

theorem replacementPredicate {K} (r : Replacement S N P T G) (e : Assignment k T G) (p : Parameter k K) :
    (e.predicate p).replacement (Replacement.lift K r) = (e.replacement r).predicate p := by
  apply ext
  . rfl
  . change @Eq (Replacement S N (K :: P) Q H)
      (Replacement.compose (Replacement.lift K r) e.terms (Replacement.cons p.label e.predicates))
      (Replacement.cons p.label (Replacement.compose r e.terms e.predicates))
    rw [Replacement.composeBind, Replacement.liftMapTerms, bindLiftCons]
    rfl
  . funext J i
    cases i with
    | here =>
      change (p.candidate.reindex ((Action.dropArguments k K).liftArguments K)).reindex
        (Action.arguments (Binding.History.arguments K k) (composeSubstitution (formalArguments K G) (underArguments K e.terms))) = p.candidate
      have formal : @Eq (Substitution S K (K ++ H))
          (composeSubstitution (formalArguments K G) (underArguments K e.terms)) (formalArguments K H) := by
        funext s v
        exact underFormal e.terms v
      rw [formal, Saturated.reindexComposition, Action.liftDropOpen, Saturated.reindexIdentity]
    | there i =>
      change (interpretation ((r i).rename (fun i => .there i))).eval ((e.predicate p).arguments J) = _
      rw [interpretationRename, argumentsPredicate]
      rfl

theorem replacementFresh {s} (allowed : List.Mem s N) (r : Replacement S N P T G) (e : Assignment k T G) :
    (e.fresh s allowed).replacement (Replacement.mapTerms r (weakeningSubstitution s)) = (e.replacement r).fresh s allowed := by
  apply ext
  . rfl
  . change @Eq (Replacement S N P Q (s :: H))
      (Replacement.compose (Replacement.mapTerms r (weakeningSubstitution s)) (Lucifer.HigherOrder.Quantified.liftSubstitution s e.terms)
        (Replacement.mapTerms e.predicates (weakeningSubstitution s)))
      (Replacement.mapTerms (Replacement.compose r e.terms e.predicates) (weakeningSubstitution s))
    rw [Replacement.composeBind, Replacement.mapTermsComposition, weakenLift,
      <- Replacement.mapTermsComposition, <- Replacement.bindMapTerms]
    rfl
  . funext K i
    change (interpretation ((r i).substitute (underArguments K (weakeningSubstitution s)))).eval ((e.fresh s allowed).arguments K) = _
    rw [interpretationSubstitute, argumentsRestrictTerms, freshWeaken, <- argumentsTransport, Expression.natural]
    rfl

theorem applyReplacement (r : Replacement S N P T G) (e : Assignment k T G) (a : Formula S N P G) :
    e.apply (a.replace r) = (e.replacement r).apply a := by
  unfold apply replacement
  rw [Formula.replaceSubstitute, Formula.replaceComposition, <- Replacement.composeBind]
end Assignment

theorem interpretationReplace {P G} (a : Formula S N P G) {T} (r : Replacement S N P T G)
    {Q H} {k : History S N Q H} (e : Assignment k T G) :
    (interpretation (a.replace r)).eval e = (interpretation a).eval (e.replacement r) := by
  induction a generalizing T Q H with
  | fixed a => cases a <;> rfl
  | pred i args =>
    change (interpretation ((r i).substitute (appendSubstitution args (identitySubstitution _)))).eval e =
      ((interpretation (r i)).eval (e.arguments _)).reindex (Action.arguments k (composeSubstitution args e.terms))
    rw [interpretationSubstitute, <- Expression.natural, Assignment.argumentsOpen]
  | tensor a b ha hb => exact congr (congrArg Saturated.tensor (ha r e)) (hb r e)
  | lolli a b ha hb => exact congr (congrArg Saturated.lolli (ha r e)) (hb r e)
  | conj a b ha hb => exact congr (congrArg Saturated.conj (ha r e)) (hb r e)
  | plus a b ha hb => exact congr (congrArg Saturated.plus (ha r e)) (hb r e)
  | bang a ha => exact congrArg Saturated.bang (ha r e)
  | all s a ha =>
    apply Saturated.ext
    funext R J l m g
    simp only [Formula.replace, interpretation, Expression.all, Family.universal, every,
      Expression.termFamily, termIndices, ha, Assignment.replacementTerm, Assignment.replacementTransport]
  | ex s a ha =>
    apply Saturated.ext
    change @Eq (Predicate k) (close (some _)) (close (some _))
    apply congrArg (fun x : Predicate k => @close S N Q H k x)
    funext R J l m g
    simp only [some, Expression.termFamily, termIndices, ha, Assignment.replacementTerm, Assignment.replacementTransport]
  | nabla s allowed a ha =>
    apply Saturated.ext
    change @Eq (Predicate k) (close (block s allowed _ e)) (close (block s allowed _ (e.replacement r)))
    apply congrArg (fun x : Predicate k => @close S N Q H k x)
    funext R J l m g
    simp only [block, ha, Assignment.replacementFresh, Assignment.replacementTransport]
  | allPred K a ha =>
    apply Saturated.ext
    funext R J l m g
    simp only [Formula.replace, interpretation, Expression.allPred, Family.universal, every,
      Expression.predicateFamily, predicateIndices, ha, Assignment.replacementPredicate, Assignment.replacementTransport]
  | exPred K a ha =>
    apply Saturated.ext
    change @Eq (Predicate k) (close (some _)) (close (some _))
    apply congrArg (fun x : Predicate k => @close S N Q H k x)
    funext R J l m g
    simp only [some, Expression.predicateFamily, predicateIndices, ha, Assignment.replacementPredicate, Assignment.replacementTransport]

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
