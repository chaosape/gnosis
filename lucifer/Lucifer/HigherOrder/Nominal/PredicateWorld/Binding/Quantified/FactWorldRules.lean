import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.FactWorld
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutElimination
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.GenericRules

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.AssumedFacts
variable {S : Signature} {N : List (Ty S.arity)} {P G} {w : World S N P G}

theorem cutElimination {g : Context S N P G} {c} (p : Provable w g c) : CutFree w g c :=
  Quantified.cutElimination p

theorem cutAdmissible {g d : Context S N P G} {a c}
    (producer : CutFree w g a) (consumer : CutFree w (a :: d) c) : CutFree w (g ++ d) c := by
  have first := Quantified.cutAdmissible producer (Quantified.Derives.exchange List.perm_middle consumer)
  have perm : ((w.facts.map Formula.fact ++ g) ++ (w.facts.map Formula.fact ++ d)).Perm
      (w.facts.map Formula.fact ++ w.facts.map Formula.fact ++ (g ++ d)) := by
    have middle : (g ++ w.facts.map Formula.fact).Perm (w.facts.map Formula.fact ++ g) := List.perm_append_comm
    simpa only [List.append_assoc] using
      (middle.append_right d).append_left (w.facts.map Formula.fact)
  exact (Quantified.Derives.exchange perm first).contractFacts w.facts

theorem identity (a : Formula S N P G) : CutFree w [a] a := Quantified.Derives.dropFacts w.facts .id

theorem fact {f : Equational.Fact S N G} (pf : w.Proves f) : CutFree w [] (.fact f) := by
  simpa only [CutFree, Derives, List.append_nil] using (Quantified.Derives.facts pf : Quantified.CutFree w.history _ _)

theorem absurd (pf : w.Inconsistent) (g : Context S N P G) (c : Formula S N P G) : CutFree w g c :=
  Quantified.Derives.absurdFacts pf

/-- Discharging a newly assumed fact is exchange of the explicit pure prefix;
    it consumes no unrelated linear resource and introduces no object cut. -/
theorem assumeLeft {mode : Mode} (f : Equational.Fact S N G) {g : Context S N P G} {c}
    (p : Derives mode (w.assume f) g c) : Derives mode w (.fact f :: g) c :=
  Quantified.Derives.exchange List.perm_middle.symm p

theorem proveAssumption {f : Equational.Fact S N G} (pf : w.Proves f) {g : Context S N P G} {c}
    (p : CutFree (w.assume f) g c) : CutFree w g c := cutAdmissible (fact pf) (assumeLeft f p)

theorem replaceFacts {fs : List (Equational.Fact S N G)} {g : Context S N P G} {c}
    (supplied : forall f, List.Mem f fs -> w.Proves f)
    (p : CutFree (.mk w.history fs) g c) : CutFree w g c := by
  induction fs generalizing g with
  | nil => exact p.dropFacts w.facts
  | cons f fs ih =>
    have opened : CutFree (.mk w.history fs) (.fact f :: g) c :=
      Quantified.Derives.exchange List.perm_middle.symm p
    exact cutAdmissible (fact (supplied f (.head _))) (ih (fun a mem => supplied a (.tail _ mem)) opened)

theorem Derives.transport {mode : Mode} {Q H} {v : World S N Q H} (m : World.Map w v)
    {g : Context S N P G} {c} (p : Derives mode w g c) : Derives mode v (mapContext m.scope g) (m.scope.apply c) := by
  have normalized := Quantified.cutElimination (p.changeMode (fun _ => rfl))
  have transported := normalized.substitute m.scope
  simp only [mapContext, List.map_append, worldMapFactContext] at transported
  have result : CutFree v (mapContext m.scope g) (m.scope.apply c) := by
    apply replaceFacts (fs := w.facts.map (Equational.Fact.substitute m.scope.terms)) ?_ transported
    intro f member
    let .intro a (.intro mem eq) := List.mem_map.mp member
    subst f
    exact m.facts a mem
  exact result.ofCutFree mode

theorem allRight {mode : Mode} {s} {g : Context S N P G} {a : Formula S N P (s :: G)}
    (p : Derives mode (w.ordinary s) (weakenTerm s g) a) : Derives mode w g (.all s a) := by
  apply Quantified.Derives.allR
  simpa only [Derives, World.ordinary, weakenTerm, List.map_append, List.map_map, Function.comp_def, Formula.factSubstitute] using p

theorem nablaRight {mode : Mode} {s} {allowed : List.Mem s N} {g : Context S N P G} {a : Formula S N P (s :: G)}
    (p : Derives mode (w.fresh s allowed) (weakenTerm s g) a) : Derives mode w g (.nabla s allowed a) := by
  apply Quantified.Derives.nablaR
  simpa only [Derives, World.fresh, weakenTerm, List.map_append, List.map_map, Function.comp_def, Formula.factSubstitute] using p

theorem allPredicateRight {mode : Mode} {K} {g : Context S N P G} {a : Formula S N (K :: P) G}
    (p : Derives mode (w.predicate K) (weakenPredicate K g) a) : Derives mode w g (.allPred K a) := by
  apply Quantified.Derives.allPredR
  simpa only [Derives, World.predicate, weakenPredicate, List.map_append, List.map_map,
    Function.comp_def, Formula.factRename] using p

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.AssumedFacts
