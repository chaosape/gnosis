import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateInterpretation

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution liftSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

namespace Assignment
variable {P G Q H} {k : History S N Q H}

theorem transportIdentity (e : Assignment k P G) : e.transport (Action.identity k) = e := by
  apply ext
  . exact Inductive.Positive.argsIdentity e.terms
  . change @Eq (Replacement S N P Q H) (Replacement.compose e.predicates (identitySubstitution H) (Replacement.identity Q H)) _
    rw [Replacement.composeBind, Replacement.mapTermsIdentity, Replacement.bindRightIdentity]
  . exact Valuation.transportIdentity e.values

def termBody {s} (e : Assignment k P G) (a : Formula S N P (s :: G)) : Formula S N Q (s :: H) :=
  (a.substitute (liftSubstitution s e.terms)).replace (Replacement.mapTerms e.predicates (weakeningSubstitution s))

def predicateBody {K} (e : Assignment k P G) (a : Formula S N (K :: P) G) : Formula S N (K :: Q) H :=
  (a.substitute e.terms).replace (Replacement.lift K e.predicates)

theorem applyTerm {s} (e : Assignment k P G) (a : Formula S N P (s :: G)) (t : Term S H s) :
    (e.term t).apply a = (e.termBody a).instantiateTerm t := by
  change (a.substitute (Scoped.History.assign t e.terms)).replace e.predicates =
    ((a.substitute (liftSubstitution s e.terms)).replace (Replacement.mapTerms e.predicates (weakeningSubstitution s))).substitute (Substitution.single t)
  rw [Formula.replaceSubstitute, Formula.substituteComposition, Replacement.mapTermsComposition,
    weakenSingle, Replacement.mapTermsIdentity]
  congr 2
  funext s v
  cases v with
  | here => rfl
  | there v => exact (instantiateWeaken (e.terms v) t).symm

theorem applyPredicate {K} (e : Assignment k P G) (a : Formula S N (K :: P) G) (p : Parameter k K) :
    (e.predicate p).apply a = (e.predicateBody a).instantiatePredicate p.label := by
  change (a.substitute e.terms).replace (Replacement.cons p.label e.predicates) =
    ((a.substitute e.terms).replace (Replacement.lift K e.predicates)).replace (Replacement.single p.label)
  rw [Formula.replaceComposition, Replacement.bindLiftSingle]

def eigenTerm (s : Ty S.arity) (e : Assignment k P G) : Assignment (.ordinary s k) P (s :: G) :=
  (e.transport (Action.ofMap (.dropOrdinary k s))).term (.var .here)

def eigenParameter (K : List (Ty S.arity)) (k : History S N Q H) : Parameter (.predicate K k) K where
  label := .pred .here (formalArguments K H)
  candidate := proofCandidate (.pred .here (formalArguments K H))
  represents := proofRepresents _
  respectful := proofRespectsArguments _

def eigenPredicate (K : List (Ty S.arity)) (e : Assignment k P G) : Assignment (.predicate K k) (K :: P) G :=
  (e.transport (Action.ofMap (.dropPredicate k K))).predicate (eigenParameter K k)

theorem eigenTermLabel {s} (e : Assignment k P G) (a : Formula S N P (s :: G)) :
    (e.eigenTerm s).apply a = e.termBody a := by
  change (a.substitute (Scoped.History.assign (.var .here) (composeSubstitution e.terms (weakeningSubstitution s)))).replace
    (Replacement.compose e.predicates (weakeningSubstitution s) (Replacement.identity Q (s :: H))) = _
  rw [Replacement.composeBind, Replacement.bindRightIdentity]
  unfold termBody
  congr 2
  funext u v
  cases v with
  | here => rfl
  | there v => exact Lucifer.HigherOrder.Quantified.substituteByWeakening s (e.terms v)

theorem eigenPredicateLabel {K} (e : Assignment k P G) (a : Formula S N (K :: P) G) :
    (e.eigenPredicate K).apply a = e.predicateBody a := by
  change (a.substitute (composeSubstitution e.terms (identitySubstitution H))).replace
    (Replacement.cons (.pred .here (formalArguments K H))
      (Replacement.compose e.predicates (identitySubstitution H) (fun i => .pred (.there i) (formalArguments _ H)))) = _
  rw [Inductive.Positive.argsIdentity, Replacement.composeBind, Replacement.mapTermsIdentity]
  congr 1
  funext J i
  cases i with
  | here => rfl
  | there i =>
    change ((e.predicates i).replace (Replacement.mapTerms (fun i => .pred (.there i) (formalArguments _ H)) (captureArguments J H))) = _
    change (e.predicates i).replace (Replacement.mapTerms (Replacement.rename (fun i => .there i) (Replacement.identity Q H)) (captureArguments J H)) = _
    rw [<- Replacement.renameMapTerms, <- Formula.replaceRename]
    change ((e.predicates i).replace (Replacement.mapTerms (Replacement.identity Q H) (captureArguments J H))).rename (fun i => .there i) = _
    rw [Replacement.identityMapTerms, Formula.replaceIdentity]
    rfl
end Assignment
end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
