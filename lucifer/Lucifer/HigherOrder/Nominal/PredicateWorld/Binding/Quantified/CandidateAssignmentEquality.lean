import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateArguments
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateFactRelation

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

namespace Assignment
variable {P G Q H R J} {k : History S N Q H} {l : History S N R J}

structure EqualTerms (fs : List (Equational.Fact S N H)) (e f : Assignment k P G) : Prop where
  terms : forall {s} (v : Var G s), Equational.Entails k.terms fs (.equal (e.terms v) (f.terms v))
  predicates : @Eq (Replacement S N P Q H) e.predicates f.predicates
  values : @Eq (Valuation k P) e.values f.values

namespace EqualTerms
variable {fs : List (Equational.Fact S N H)} {e f : Assignment k P G}

theorem symm (eq : EqualTerms fs e f) : EqualTerms fs f e :=
  .mk (fun v => .symm (eq.terms v)) eq.predicates.symm eq.values.symm

theorem transport (eq : EqualTerms fs e f) (m : Action k l) :
    EqualTerms (fs.map (Equational.Fact.substitute m.terms)) (e.transport m) (f.transport m) where
  terms := fun v => m.assumedFactTransport (eq.terms v)
  predicates := by
    change @Eq (Replacement S N P R J) (Replacement.compose e.predicates m.terms m.predicates)
      (Replacement.compose f.predicates m.terms m.predicates)
    rw [eq.predicates]
  values := congrArg (Valuation.transport m) eq.values

theorem term (eq : EqualTerms fs e f) {s} (t : Term S H s) : EqualTerms fs (e.term t) (f.term t) where
  terms := by intro u v; cases v with
    | here => exact .refl t
    | there v => exact eq.terms v
  predicates := eq.predicates
  values := eq.values

theorem predicate (eq : EqualTerms fs e f) {K} (p : Parameter k K) :
    EqualTerms fs (e.predicate p) (f.predicate p) where
  terms := eq.terms
  predicates := congrArg (Replacement.cons p.label) eq.predicates
  values := by
    change @Eq (Valuation k (K :: P)) _ _
    funext J i
    cases i with
    | here => rfl
    | there i => exact congrArg (fun x : Valuation k P => x i) eq.values

theorem fresh (eq : EqualTerms fs e f) (s : Ty S.arity) (allowed : List.Mem s N) :
    EqualTerms (fs.map (Equational.Fact.substitute (weakeningSubstitution s))) (e.fresh s allowed) (f.fresh s allowed) := by
  rw [freshAsTerm, freshAsTerm]
  exact (eq.transport (Action.ofMap (.dropFresh k s allowed))).term (.var .here)

end EqualTerms

/-- Only the formal part of an argument assignment can differ. Equal capture
    actions force literal equality of predicate labels and candidate values. -/
theorem argumentsEqual {K} (e : Assignment k P G) {R J} {l : History S N R J}
    {fs : List (Equational.Fact S N J)} {m n : Action (Binding.History.arguments K k) l}
    (eq : ArgumentEquality fs m n) : EqualTerms fs ((e.arguments K).transport m) ((e.arguments K).transport n) where
  terms := fun v => Equational.Entails.termSubstitution m.terms n.terms
    ((e.arguments K).terms v) eq.terms
  predicates := by
    have same := congrArg (fun a : Action k l =>
      @Replacement.compose S N P Q R H J e.predicates a.terms a.predicates) eq.captures
    change @Eq (Replacement S N P R J)
      (Replacement.compose (Replacement.mapTerms e.predicates (captureArguments K H)) m.terms m.predicates)
      (Replacement.compose (Replacement.mapTerms e.predicates (captureArguments K H)) n.terms n.predicates)
    have drop : @Eq (Replacement S N P Q (K ++ H))
        (Replacement.compose e.predicates (Action.dropArguments k K).terms (Action.dropArguments k K).predicates)
        (Replacement.mapTerms e.predicates (captureArguments K H)) := by
      change @Eq (Replacement S N P Q (K ++ H))
        (Replacement.compose e.predicates (captureArguments K H) (Replacement.identity Q (K ++ H))) _
      rw [Replacement.composeBind, Replacement.bindRightIdentity]
    rw [<- drop, Replacement.composeAssociative, Replacement.composeAssociative]
    exact same
  values := by
    change @Eq (Valuation l P)
      (Valuation.transport m (Valuation.transport (Action.dropArguments k K) e.values))
      (Valuation.transport n (Valuation.transport (Action.dropArguments k K) e.values))
    rw [Valuation.transportComposition, Valuation.transportComposition, eq.captures]

end Assignment

theorem appendArgumentsEqual {Q H} {k : History S N Q H} {fs : List (Equational.Fact S N H)}
    {K G} (a b : Substitution S K H) (capture : Substitution S G H)
    (eq : forall {s} (v : Var K s), Equational.Entails k.terms fs (.equal (a v) (b v))) :
    forall {s} (v : Var (K ++ G) s), Equational.Entails k.terms fs
      (.equal (appendSubstitution a capture v) (appendSubstitution b capture v)) := by
  induction K with
  | nil => intro s v; exact .refl _
  | cons t K ih =>
    intro s v
    cases v with
    | here => exact eq .here
    | there v => exact ih (fun z => a (.there z)) (fun z => b (.there z)) (fun z => eq (.there z)) v

theorem argumentsEquality {Q H K} {k : History S N Q H} {fs : List (Equational.Fact S N H)}
    (a b : Substitution S K H)
    (eq : forall {s} (v : Var K s), Equational.Entails k.terms fs (.equal (a v) (b v))) :
    ArgumentEquality fs (Action.arguments k a) (Action.arguments k b) :=
  .ofCaptures (by rw [Action.dropOpen, Action.dropOpen]) (appendArgumentsEqual a b (identitySubstitution H) eq)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
