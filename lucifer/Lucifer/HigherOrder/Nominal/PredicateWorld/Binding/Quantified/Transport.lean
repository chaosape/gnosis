import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Derivation

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
variable {S : Signature} {N : List (Ty S.arity)}

/-- Substitution preserves proof mode, including absence of cut. Predicate
    witnesses may be arbitrary open formulas of the binding syntax. -/
theorem Derives.substitute {mode : Mode} {P G} {h : History S N P G} {g c}
    (p : Derives mode h g c) {Q H} {k : History S N Q H} (m : WorldMap h k) :
    Derives mode k (mapContext m g) (m.apply c) := by
  induction p generalizing Q H with
  | id => exact .id
  | exchange perm _ ih => exact .exchange (perm.map m.apply) (ih m)
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL (ih m)
  | factR fact _ ih =>
    simpa only [WorldMap.apply, Formula.factSubstitute, Formula.factReplace] using
      (Derives.factR (historyFactTransport fact m) (ih m))
  | factL fact _ ih =>
    simpa only [mapContext, List.map_cons, WorldMap.apply, Formula.factSubstitute, Formula.factReplace] using
      (Derives.factL (fact.substitute m.terms) (ih m))
  | rewrite eq _ ih =>
    simpa only [mapContext, List.map_append, worldMapFactContext] using
      (Derives.rewrite (eq.transport m) (ih m))
  | facts pf =>
    simpa only [mapContext, worldMapFactContext, WorldMap.apply, Formula.factSubstitute, Formula.factReplace] using
      (Derives.facts (assumedFactTransport pf m))
  | contractFact fact _ ih =>
    have premise := ih m
    simp only [mapContext, List.map_cons, WorldMap.apply, Formula.factSubstitute, Formula.factReplace] at premise |-
    exact Derives.contractFact (fact.substitute m.terms) premise
  | absurdFacts pf =>
    simpa only [mapContext, List.map_append, worldMapFactContext] using
      (Derives.absurdFacts (g := mapContext m _) (c := m.apply _) (assumedConflictTransport pf m))
  | tensorR _ _ ih jh =>
    have result := Derives.tensorR (ih m) (jh m)
    simp only [mapContext, List.map_append] at result |-
    exact result
  | tensorL _ ih => exact .tensorL (ih m)
  | lolliR _ ih => exact .lolliR (ih m)
  | lolliL _ _ ih jh =>
    have result := Derives.lolliL (ih m) (jh m)
    simp only [mapContext, List.map_cons, List.map_append] at result |-
    exact result
  | withR _ _ ih jh => exact .withR (ih m) (jh m)
  | withL1 _ ih => exact .withL1 (ih m)
  | withL2 _ ih => exact .withL2 (ih m)
  | plusR1 _ ih => exact .plusR1 (ih m)
  | plusR2 _ ih => exact .plusR2 (ih m)
  | plusL _ _ ih jh => exact .plusL (ih m) (jh m)
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote reusable _ ih => exact .promote (mapReusable m reusable) (ih m)
  | derelict _ ih => exact .derelict (ih m)
  | weaken _ ih => exact .weaken (ih m)
  | contract _ ih => exact .contract (ih m)
  | allR _ ih =>
    apply Derives.allR
    have result := ih (.liftOrdinary _ m)
    simp only [mapTermWeakening] at result
    exact result
  | allL t _ ih =>
    apply Derives.allL (subst m.terms t)
    have result := ih m
    simp only [mapContext, List.map_cons, WorldMap.applyInstantiateTerm] at result
    exact result
  | exR t _ ih =>
    apply Derives.exR (subst m.terms t)
    have result := ih m
    simp only [WorldMap.applyInstantiateTerm] at result
    exact result
  | exL _ ih =>
    simp only [mapContext, List.map_cons, WorldMap.applyExistsTerm]
    apply Derives.exL
    have p := ih (.liftOrdinary _ m)
    have result := p
    simp only [mapContext, List.map_cons, weakenTerm, List.map_map, Function.comp_def,
      WorldMap.applyLiftOrdinary] at result |-
    exact result
  | allPredR _ ih =>
    apply Derives.allPredR
    have result := ih (.liftPredicate _ m)
    simp only [mapPredicateWeakening] at result
    exact result
  | allPredL value _ ih =>
    apply Derives.allPredL ((m.liftArguments _).apply value)
    have result := ih m
    simp only [mapContext, List.map_cons, WorldMap.applyInstantiatePredicate] at result
    exact result
  | exPredR value _ ih =>
    apply Derives.exPredR ((m.liftArguments _).apply value)
    have result := ih m
    simp only [WorldMap.applyInstantiatePredicate] at result
    exact result
  | exPredL _ ih =>
    simp only [mapContext, List.map_cons, WorldMap.applyExistsPredicate]
    apply Derives.exPredL
    have p := ih (.liftPredicate _ m)
    have result := p
    simp only [mapContext, List.map_cons, weakenPredicate, List.map_map, Function.comp_def,
      WorldMap.applyLiftPredicate] at result |-
    exact result
  | @blockR P G s allowed h bodies g b _ ih =>
    have result := ih (.liftFresh s allowed m)
    have proof := Derives.blockR (g := mapContext m g) (bodies := mapContext (.liftFresh s allowed m) bodies)
      (by simpa only [mapContext, List.map_append, weakenTerm, List.map_map, Function.comp_def, WorldMap.applyLiftFresh] using result)
    simpa only [mapContext, List.map_append, List.map_map, Function.comp_def, WorldMap.applyNabla] using proof
  | @blockL P G s allowed h bodies g c _ ih =>
    have result := ih (.liftFresh s allowed m)
    have proof := Derives.blockL (g := mapContext m g) (bodies := mapContext (.liftFresh s allowed m) bodies)
      (c := m.apply c)
      (by simpa only [mapContext, List.map_append, weakenTerm, List.map_map, Function.comp_def, WorldMap.applyLiftFresh] using result)
    simpa only [mapContext, List.map_append, List.map_map, Function.comp_def, WorldMap.applyNabla] using proof
  | cut eq _ _ ih jh => simpa only [mapContext, List.map_append] using Derives.cut eq (ih m) (jh m)

theorem Derives.changeMode {mode next : Mode} (allow : mode = .full -> next = .full)
    {P G} {h : History S N P G} {g c} (p : Derives mode h g c) : Derives next h g c := by
  induction p with
  | id => exact .id
  | exchange perm _ ih => exact .exchange perm ih
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | factR fact _ ih => exact .factR fact ih
  | factL fact _ ih => exact .factL fact ih
  | rewrite eq _ ih => exact .rewrite eq ih
  | facts pf => exact .facts pf
  | contractFact fact _ ih => exact .contractFact fact ih
  | absurdFacts pf => exact .absurdFacts pf
  | tensorR _ _ ih jh => exact .tensorR ih jh
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih jh => exact .lolliL ih jh
  | withR _ _ ih jh => exact .withR ih jh
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih jh => exact .plusL ih jh
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote reusable _ ih => exact .promote reusable ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | allR _ ih => exact .allR ih
  | allL t _ ih => exact .allL t ih
  | exR t _ ih => exact .exR t ih
  | exL _ ih => exact .exL ih
  | allPredR _ ih => exact .allPredR ih
  | allPredL value _ ih => exact .allPredL value ih
  | exPredR value _ ih => exact .exPredR value ih
  | exPredL _ ih => exact .exPredL ih
  | blockR _ ih => exact .blockR ih
  | blockL _ ih => exact .blockL ih
  | cut eq _ _ ih jh => exact .cut (allow eq) ih jh

theorem Derives.ofCutFree {P G} {h : History S N P G} {g c} (p : CutFree h g c) (mode : Mode) :
    Derives mode h g c := p.changeMode (fun eq => Mode.noConfusion eq)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
