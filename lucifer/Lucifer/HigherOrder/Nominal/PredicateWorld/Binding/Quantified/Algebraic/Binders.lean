import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Fiber
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Maps

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Canonical
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
open Lucifer.HigherOrder.Quantified.Indexed (Hom)
variable {S : Signature} {N : List (Ty S.arity)} {P Q G H s K}

/-- Descend an entailment-preserving operation without choosing representatives. -/
def descend {h : History S N P G} {k : History S N Q H}
    (f : Formula S N P G -> Formula S N Q H)
    (mono : forall {a b}, Entails (w := h) a b -> Entails (w := k) (f a) (f b)) (x : Value h) : Value k :=
  Quotient.liftOn x (fun a => denote k (f a)) (fun _ _ eq => Quotient.sound (.intro (mono eq.1) (mono eq.2)))

def reindex {h : History S N P G} {k : History S N Q H} (m : Action h k) : Hom (fiber h) (fiber k) where
  map := descend m.apply (fun p => p.action m)
  mono := by
    apply Lucifer.Quotient.onTwo
    exact fun _ _ p => p.action m
  unit := rfl
  mul := Lucifer.Quotient.onTwo (fun _ _ => rfl)
  hom := Lucifer.Quotient.onTwo (fun _ _ => rfl)
  meet := Lucifer.Quotient.onTwo (fun _ _ => rfl)
  join := Lucifer.Quotient.onTwo (fun _ _ => rfl)
  greatest := rfl
  least := rfl
  box := fun x => Quotient.inductionOn x (fun _ => rfl)

theorem allCounit (h : History S N P G) (a : Formula S N P (s :: G)) :
    Entails (w := .ordinary s h) ((Formula.all s a).substitute (weakeningSubstitution s)) a := by
  apply Derives.allL (.var .here)
  rw [termEigen]
  exact .id

theorem exUnit (h : History S N P G) (a : Formula S N P (s :: G)) :
    Entails (w := .ordinary s h) a ((Formula.ex s a).substitute (weakeningSubstitution s)) := by
  apply Derives.exR (.var .here)
  rw [termEigen]
  exact .id

theorem allPredCounit (h : History S N P G) (a : Formula S N (K :: P) G) :
    Entails (w := .predicate K h) ((Formula.allPred K a).rename (fun i => .there i)) a := by
  apply Derives.allPredL (.pred .here (formalArguments K G))
  rw [predicateEigen]
  exact .id

theorem exPredUnit (h : History S N P G) (a : Formula S N (K :: P) G) :
    Entails (w := .predicate K h) a ((Formula.exPred K a).rename (fun i => .there i)) := by
  apply Derives.exPredR (.pred .here (formalArguments K G))
  rw [predicateEigen]
  exact .id

theorem allAdjoint (h : History S N P G) (a : Formula S N P G) (b : Formula S N P (s :: G)) :
    Entails (w := .ordinary s h) (a.substitute (weakeningSubstitution s)) b <-> Entails (w := h) a (.all s b) := by
  constructor
  . exact fun p => .allR p
  . intro p
    have weakened := p.action (Action.ofMap (.dropOrdinary h s))
    simp only [Action.context, List.map_cons, List.map_nil, termWeakeningApply] at weakened
    exact compose weakened (allCounit h b)

theorem exAdjoint (h : History S N P G) (a : Formula S N P (s :: G)) (b : Formula S N P G) :
    Entails (w := h) (.ex s a) b <-> Entails (w := .ordinary s h) a (b.substitute (weakeningSubstitution s)) := by
  constructor
  . intro p
    have weakened := p.action (Action.ofMap (.dropOrdinary h s))
    simp only [Action.context, List.map_cons, List.map_nil, termWeakeningApply] at weakened
    exact compose (exUnit h a) weakened
  . exact fun p => .exL p

theorem allPredAdjoint (h : History S N P G) (a : Formula S N P G) (b : Formula S N (K :: P) G) :
    Entails (w := .predicate K h) (a.rename (fun i => .there i)) b <-> Entails (w := h) a (.allPred K b) := by
  constructor
  . exact fun p => .allPredR p
  . intro p
    have weakened := p.action (Action.ofMap (.dropPredicate h K))
    simp only [Action.context, List.map_cons, List.map_nil, predicateWeakeningApply] at weakened
    exact compose weakened (allPredCounit h b)

theorem exPredAdjoint (h : History S N P G) (a : Formula S N (K :: P) G) (b : Formula S N P G) :
    Entails (w := h) (.exPred K a) b <-> Entails (w := .predicate K h) a (b.rename (fun i => .there i)) := by
  constructor
  . intro p
    have weakened := p.action (Action.ofMap (.dropPredicate h K))
    simp only [Action.context, List.map_cons, List.map_nil, predicateWeakeningApply] at weakened
    exact compose (exPredUnit h a) weakened
  . exact fun p => .exPredL p

def universal (h : History S N P G) (s : Ty S.arity) : Value (.ordinary s h) -> Value h :=
  descend (.all s) (fun {a _} p => (allAdjoint h _ _).mp (compose (allCounit h a) p))

def existential (h : History S N P G) (s : Ty S.arity) : Value (.ordinary s h) -> Value h :=
  descend (.ex s) (fun {_ b} p => (exAdjoint h _ _).mpr (compose p (exUnit h b)))

def predicateUniversal (h : History S N P G) (K : List (Ty S.arity)) : Value (.predicate K h) -> Value h :=
  descend (.allPred K) (fun {a _} p => (allPredAdjoint h _ _).mp (compose (allPredCounit h a) p))

def predicateExistential (h : History S N P G) (K : List (Ty S.arity)) : Value (.predicate K h) -> Value h :=
  descend (.exPred K) (fun {_ b} p => (exPredAdjoint h _ _).mpr (compose p (exPredUnit h b)))

def generic (h : History S N P G) (s : Ty S.arity) (allowed : List.Mem s N) : Value (.fresh s allowed h) -> Value h :=
  descend (.nabla s allowed) (fun {a _} p => Derives.blockR (bodies := [a]) (g := []) p)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Canonical
