import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Syntax

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
open Inductive.Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Fixed leaves are limited to atoms, tests and units. No hidden connective,
    binder or inductive definition is permitted in an expanded formula. -/
def primitive {G} : Inductive.Positive.Formula S N G -> Prop
  | .atom _ _ | .equal _ _ | .fresh _ _ _ _ | .one | .top | .zero => True
  | .tensor _ _ | .lolli _ _ | .conj _ _ | .plus _ _ | .bang _
  | .all _ _ | .ex _ _ | .nabla _ _ _ | .mu _ _ _ => False

def Expanded {P G} : Formula S N P G -> Prop
  | .fixed a => primitive a
  | .pred _ _ => True
  | .tensor a b | .lolli a b | .conj a b | .plus a b => Expanded a /\ Expanded b
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a | .allPred _ a | .exPred _ a => Expanded a

theorem Expanded.substitute {P G H} {a : Formula S N P G} (ha : Expanded a) (sigma : Substitution S G H) :
    Expanded (a.substitute sigma) := by
  induction a generalizing H with
  | fixed a => cases a <;> exact ha
  | pred _ _ => trivial
  | tensor a b ia ib | lolli a b ia ib | conj a b ia ib | plus a b ia ib => exact .intro (ia ha.1 _) (ib ha.2 _)
  | bang a ia | all s a ia | ex s a ia | nabla s allowed a ia | allPred K a ia | exPred K a ia => exact ia ha _

theorem expandedArguments {P G} (K : List (Ty S.arity)) (a : Formula S N P (K ++ G)) (ha : Expanded a) :
    Expanded (allArguments K a) := by
  induction K with
  | nil => exact ha
  | cons s K ih => exact ih (.all s a) ha

theorem expandedPredicates {P G} (R : List (List (Ty S.arity))) (a : Formula S N (R ++ P) G) (ha : Expanded a) :
    Expanded (allPredicates R a) := by
  induction R with
  | nil => exact ha
  | cons K R ih => exact ih (.allPred K a) ha

theorem expandedBundle {P G} (R : List (List (Ty S.arity))) (f : {K : List (Ty S.arity)} -> Slot R K -> Formula S N P G)
    (h : forall {K} (i : Slot R K), Expanded (f i)) : Expanded (bundle R f) := by
  induction R with
  | nil => trivial
  | cons K R ih => exact .intro (h .here) (ih (fun i => f (.there i)) (fun i => h (.there i)))

theorem expandedLeast {R P G K} (b : Bodies S N R P G) (hb : forall {J} (i : Slot R J), Expanded (b i))
    (i : Slot R K) (args : Substitution S K G) : Expanded (leastAt b i args) := by
  apply expandedPredicates
  constructor
  . apply expandedBundle
    intro J j
    exact expandedArguments J _ (.intro (hb j) trivial)
  . trivial

mutual
  theorem embedExpanded {P G} (a : Inductive.Positive.Formula S N G) : Expanded (embed (P := P) a) := by
    match a with
    | .atom _ _ | .equal _ _ | .fresh _ _ _ _ | .one | .top | .zero => trivial
    | .tensor a b | .lolli a b | .conj a b | .plus a b => exact .intro (embedExpanded a) (embedExpanded b)
    | .bang a | .all s a | .ex s a | .nabla s allowed a => exact embedExpanded a
    | .mu b i args => exact expandedLeast (bodies b) (fun j => (patternExpanded (b j)).substitute _) i args
  termination_by structural a
  theorem patternExpanded {R P G sign} (a : Inductive.Positive.Pattern S N R sign G) : Expanded (pattern (P := P) a) := by
    match a with
    | .recur _ _ => trivial
    | .fixed a => exact embedExpanded a
    | .tensor a b | .lolli a b | .conj a b | .plus a b => exact .intro (patternExpanded a) (patternExpanded b)
    | .bang a | .all s a | .ex s a | .nabla s allowed a => exact patternExpanded a
  termination_by structural a
end

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
