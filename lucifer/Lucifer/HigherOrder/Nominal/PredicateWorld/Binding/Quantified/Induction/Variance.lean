import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.CandidateOrder
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateInstances

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Candidates
open Inductive.Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)}

abbrev Mask (P : List (List (Ty S.arity))) := {K : List (Ty S.arity)} -> Slot P K -> Bool

def extendMask {P} (K : List (Ty S.arity)) (mask : Mask P) : Mask (K :: P) := fun i => match i with
  | .here => false
  | .there j => mask j

/-- A syntactic signed-occurrence certificate. Predicate quantifiers bind
    inactive slots; a recursive occurrence must have positive total sign. -/
inductive Variance : {P G : _} -> Mask P -> Bool -> Formula S N P G -> Prop where
  | fixed {P G mask sign} (a : Inductive.Positive.Formula S N G) : Variance (P := P) mask sign (.fixed a)
  | inactive {P G K mask sign} (i : Slot P K) (args : Substitution S K G) : mask i = false -> Variance mask sign (.pred i args)
  | active {P G K mask} (i : Slot P K) (args : Substitution S K G) : mask i = true -> Variance mask true (.pred i args)
  | tensor {P G mask sign a b} : Variance (P := P) (G := G) mask sign a -> Variance mask sign b -> Variance mask sign (.tensor a b)
  | lolli {P G mask sign a b} : Variance (P := P) (G := G) mask (!sign) a -> Variance mask sign b -> Variance mask sign (.lolli a b)
  | conj {P G mask sign a b} : Variance (P := P) (G := G) mask sign a -> Variance mask sign b -> Variance mask sign (.conj a b)
  | plus {P G mask sign a b} : Variance (P := P) (G := G) mask sign a -> Variance mask sign b -> Variance mask sign (.plus a b)
  | bang {P G mask sign a} : Variance (P := P) (G := G) mask sign a -> Variance mask sign (.bang a)
  | all {P G mask sign s a} : Variance (P := P) (G := s :: G) mask sign a -> Variance mask sign (.all s a)
  | ex {P G mask sign s a} : Variance (P := P) (G := s :: G) mask sign a -> Variance mask sign (.ex s a)
  | nabla {P G mask sign s a} (allowed : List.Mem s N) : Variance (P := P) (G := s :: G) mask sign a -> Variance mask sign (.nabla s allowed a)
  | allPred {P G mask sign K a} : Variance (P := K :: P) (G := G) (extendMask K mask) sign a -> Variance mask sign (.allPred K a)
  | exPred {P G mask sign K a} : Variance (P := K :: P) (G := G) (extendMask K mask) sign a -> Variance mask sign (.exPred K a)

namespace Assignment
variable {P G Q H R J} {k : History S N Q H} {l : History S N R J}

structure Ordered (mask : Mask P) (es : Context S N Q H) (e f : Candidates.Assignment k P G) : Prop where
  terms : @Eq (Substitution S G H) e.terms f.terms
  inactive : forall {K} (i : Slot P K), mask i = false -> e.values i = f.values i
  active : forall {K} (i : Slot P K), mask i = true ->
    UnderContext ((Action.dropArguments k K).context es) (e.values i).predicate (f.values i).predicate

namespace Ordered
variable {mask : Mask P} {es : Context S N Q H} {e f : Candidates.Assignment k P G}

theorem transport (o : Ordered mask es e f) (m : Action k l) :
    Ordered mask (m.context es) (e.transport m) (f.transport m) where
  terms := by
    change @Eq (Substitution S G J) (Lucifer.HigherOrder.Quantified.composeSubstitution e.terms m.terms)
      (Lucifer.HigherOrder.Quantified.composeSubstitution f.terms m.terms)
    rw [o.terms]
  inactive := fun i hi => congrArg (fun x : Saturated (Binding.History.arguments _ k) => x.reindex (m.liftArguments _)) (o.inactive i hi)
  active := by
    intro K i hi
    have result : UnderContext ((m.liftArguments K).context ((Action.dropArguments k K).context es))
        ((e.values i).reindex (m.liftArguments K)).predicate ((f.values i).reindex (m.liftArguments K)).predicate :=
      UnderContext.reindex (o.active i hi) (m.liftArguments K)
    rw [Action.contextComposition, Action.dropLift, <- Action.contextComposition] at result
    exact @result

theorem term (o : Ordered mask es e f) {s} (t : Term S H s) : Ordered mask es (e.term t) (f.term t) where
  terms := congrArg (Scoped.History.assign t) o.terms
  inactive := o.inactive
  active := o.active

theorem predicate (o : Ordered mask es e f) {K} (p : Parameter k K) :
    Ordered (extendMask K mask) es (e.predicate p) (f.predicate p) where
  terms := o.terms
  inactive := by intro J i hi; cases i with
    | here => rfl
    | there i => exact o.inactive i hi
  active := by intro J i hi; cases i with
    | here => cases hi
    | there i => exact o.active i hi

theorem fresh (o : Ordered mask es e f) (s : Ty S.arity) (allowed : List.Mem s N) :
    Ordered mask (weakenTerm s es) (e.fresh s allowed) (f.fresh s allowed) := by
  rw [Candidates.Assignment.freshAsTerm, Candidates.Assignment.freshAsTerm]
  have result := (o.transport (Action.ofMap (.dropFresh k s allowed))).term (.var .here)
  rw [Action.freshContext] at result
  exact result

theorem arguments (o : Ordered mask es e f) (K : List (Ty S.arity)) :
    Ordered mask ((Action.dropArguments k K).context es) (e.arguments K) (f.arguments K) where
  terms := by
    change @Eq (Substitution S (K ++ G) (K ++ H)) (underArguments K e.terms) (underArguments K f.terms)
    rw [o.terms]
  inactive := (o.transport (Action.dropArguments k K)).inactive
  active := (o.transport (Action.dropArguments k K)).active

end Ordered
end Assignment

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
