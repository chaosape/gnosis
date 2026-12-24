import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.WorldLaws
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.HistoryFacts

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

abbrev Context (S : Signature) (N : List (Ty S.arity)) (P : List (List (Ty S.arity))) (G : List (Ty S.arity)) :=
  List (Formula S N P G)

def weakenPredicate {P G} (K : List (Ty S.arity)) (g : Context S N P G) : Context S N (K :: P) G :=
  g.map (Formula.rename (fun i => .there i))

def weakenTerm {P G} (s : Ty S.arity) (g : Context S N P G) : Context S N P (s :: G) :=
  g.map (Formula.substitute (weakeningSubstitution s))

def Reusable {P G} (g : Context S N P G) : Prop :=
  forall a, List.Mem a g -> (exists b, a = Formula.bang b) \/ (exists f, a = Formula.fact f)

def mapContext {P Q G H} {h : History S N P G} {k : History S N Q H} (m : WorldMap h k)
    (g : Context S N P G) : Context S N Q H := g.map m.apply

theorem mapPredicateWeakening {P Q G H K} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (g : Context S N P G) :
    mapContext (.liftPredicate K m) (weakenPredicate K g) = weakenPredicate K (mapContext m g) := by
  simp only [mapContext, weakenPredicate, List.map_map, Function.comp_def, WorldMap.applyLiftPredicate]

theorem mapTermWeakening {P Q G H s} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (g : Context S N P G) :
    mapContext (.liftOrdinary s m) (weakenTerm s g) = weakenTerm s (mapContext m g) := by
  simp only [mapContext, weakenTerm, List.map_map, Function.comp_def, WorldMap.applyLiftOrdinary]

theorem mapReusable {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) {g : Context S N P G} (reusable : Reusable g) : Reusable (mapContext m g) := by
  intro a member
  let .intro b (.intro hb eq) := List.mem_map.mp member
  cases reusable b hb with
  | inl boxed =>
    let .intro c hc := boxed
    subst b
    exact Or.inl (.intro (m.apply c) eq.symm)
  | inr pure =>
    let .intro f hf := pure
    subst b
    refine Or.inr (.intro (f.substitute m.terms) ?_)
    rw [<- eq]
    simp only [WorldMap.apply, Formula.factSubstitute, Formula.factReplace]

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
