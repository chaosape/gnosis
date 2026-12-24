import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateQuantifiers
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateEquality

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- A typed predicate parameter carries an arbitrary candidate and its formula
    label and equality law for formal arguments with fixed captures. It need
    not be the interpretation of its label. -/
structure Parameter {P G} (h : History S N P G) (K : List (Ty S.arity)) where
  label : Formula S N P (K ++ G)
  candidate : Saturated (Binding.History.arguments K h)
  represents : Represents label candidate
  respectful : RespectsArguments candidate.predicate

def Parameter.transport {P Q G H K} {h : History S N P G} {k : History S N Q H}
    (m : Action h k) (p : Parameter h K) : Parameter k K where
  label := (m.liftArguments K).apply p.label
  candidate := p.candidate.reindex (m.liftArguments K)
  represents := p.represents.reindex (m.liftArguments K)
  respectful := RespectsArguments.reindex p.respectful m

def predicateIndices (S : Signature) (N : List (Ty S.arity)) (K : List (Ty S.arity)) : Indices S N where
  type := fun h => Parameter h K
  map := Parameter.transport

def termIndices (S : Signature) (N : List (Ty S.arity)) (s : Ty S.arity) : Indices S N where
  type := fun {_} {G} _ => Term S G s
  map := fun m t => subst m.terms t

structure Assignment {Q H} (k : History S N Q H) (P : List (List (Ty S.arity))) (G : List (Ty S.arity)) where
  terms : Substitution S G H
  predicates : Replacement S N P Q H
  values : Valuation k P
  respectful : forall {K} (i : Inductive.Kernel.Predicate.Slot P K), RespectsArguments (values i).predicate

namespace Assignment
variable {P G Q R T H J L} {k : History S N Q H} {l : History S N R J} {v : History S N T L}

theorem ext {e f : Assignment k P G}
    (ht : @Eq (Substitution S G H) e.terms f.terms)
    (hp : @Eq (Replacement S N P Q H) e.predicates f.predicates)
    (hv : @Eq (Valuation k P) e.values f.values) : e = f := by
  cases e
  cases f
  congr 1

def transport (m : Action k l) (e : Assignment k P G) : Assignment l P G where
  terms := composeSubstitution e.terms m.terms
  predicates := Replacement.compose e.predicates m.terms m.predicates
  values := Valuation.transport m e.values
  respectful := fun i => RespectsArguments.reindex (e.respectful i) m

theorem transportComposition (m : Action k l) (n : Action l v) (e : Assignment k P G) :
    (e.transport m).transport n = e.transport (m.compose n) := by
  apply ext
  . exact Inductive.Positive.argsComposition e.terms m.terms n.terms
  . exact Replacement.composeAssociative e.predicates m.terms m.predicates n.terms n.predicates
  . exact Valuation.transportComposition m n e.values

def term {s} (t : Term S H s) (e : Assignment k P G) : Assignment k P (s :: G) where
  terms := Scoped.History.assign t e.terms
  predicates := e.predicates
  values := e.values
  respectful := e.respectful

def predicate {K} (p : Parameter k K) (e : Assignment k P G) : Assignment k (K :: P) G where
  terms := e.terms
  predicates := Replacement.cons p.label e.predicates
  values := fun i => match i with | .here => p.candidate | .there j => e.values j
  respectful := by intro K i; cases i with
    | here => exact p.respectful
    | there j => exact e.respectful j

theorem termTransport {s} (t : Term S H s) (m : Action k l) (e : Assignment k P G) :
    (e.term t).transport m = (e.transport m).term (subst m.terms t) := by
  apply ext
  . funext s v
    cases v <;> rfl
  . rfl
  . rfl

theorem predicateTransport {K} (p : Parameter k K) (m : Action k l) (e : Assignment k P G) :
    (e.predicate p).transport m = (e.transport m).predicate (p.transport m) := by
  apply ext
  . rfl
  . funext K i
    cases i <;> rfl
  . funext K i
    cases i <;> rfl

def apply (e : Assignment k P G) (a : Formula S N P G) : Formula S N Q H :=
  (a.substitute e.terms).replace e.predicates

theorem applyTransport (e : Assignment k P G) (m : Action k l) (a : Formula S N P G) :
    (e.transport m).apply a = m.apply (e.apply a) :=
  (Formula.actionComposition a e.terms e.predicates m.terms m.predicates).symm

def Represented (e : Assignment k P G) : Prop := RepresentsReplacement e.predicates e.values

theorem representedTransport {e : Assignment k P G} (he : e.Represented) (m : Action k l) :
    (e.transport m).Represented := he.transport m

theorem representedTerm {e : Assignment k P G} (he : e.Represented) {s} (t : Term S H s) :
    (e.term t).Represented := he

theorem representedPredicate {e : Assignment k P G} (he : e.Represented) {K} (p : Parameter k K) :
    (e.predicate p).Represented := by
  intro J i
  cases i with
  | here => exact p.represents
  | there j => exact he j
end Assignment
end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
