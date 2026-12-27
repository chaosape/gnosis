import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TransportResult
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FactTransport

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Structural transport computes data for all 37 constructors. It preserves
    acceptance and cut presence without using logical soundness or cut. -/
def Tree.transport {mode P G} {h : History S N P G} {g c}
    (p : Tree mode h g c) {Q H} {k : History S N Q H} (m : WorldMap h k) :
    TransportResult mode k (mapContext m g) (m.apply c) p.check p.hasCut := by
  match p with
  | .id =>
    simp only [Tree.check, Tree.hasCut]
    exact .id
  | .oneR =>
    simp only [Tree.check, Tree.hasCut]
    exact .oneR
  | .topR =>
    simp only [Tree.check, Tree.hasCut]
    exact .topR
  | .zeroL =>
    simp only [Tree.check, Tree.hasCut]
    exact .zeroL
  | .oneL p =>
    simp only [Tree.check, Tree.hasCut]
    exact .oneL (p.transport m)
  | .tensorL p =>
    simp only [Tree.check, Tree.hasCut]
    exact .tensorL (p.transport m)
  | .lolliR p =>
    simp only [Tree.check, Tree.hasCut]
    exact .lolliR (p.transport m)
  | .withL1 p =>
    simp only [Tree.check, Tree.hasCut]
    exact .withL1 (p.transport m)
  | .withL2 p =>
    simp only [Tree.check, Tree.hasCut]
    exact .withL2 (p.transport m)
  | .plusR1 p =>
    simp only [Tree.check, Tree.hasCut]
    exact .plusR1 (p.transport m)
  | .plusR2 p =>
    simp only [Tree.check, Tree.hasCut]
    exact .plusR2 (p.transport m)
  | .derelict p =>
    simp only [Tree.check, Tree.hasCut]
    exact .derelict (p.transport m)
  | .weaken p =>
    simp only [Tree.check, Tree.hasCut]
    exact .weaken (p.transport m)
  | .contract p =>
    simp only [Tree.check, Tree.hasCut]
    exact .contract (p.transport m)
  | .exchange perm p =>
    simp only [Tree.check, Tree.hasCut]
    exact .exchange (perm.map m.apply) (p.transport m)
  | .tensorR p q =>
    simp only [Tree.check, Tree.hasCut]
    have result := TransportResult.tensorR (p.transport m) (q.transport m)
    refine result.reindex ?_ ?_ ?_ ?_
    . simp only [mapContext, List.map_append]
    . simp only [WorldMap.apply, Formula.substitute, Formula.replace]
    . rfl
    . rfl
  | .lolliL p q =>
    simp only [Tree.check, Tree.hasCut]
    have result := TransportResult.lolliL (p.transport m) (q.transport m)
    refine result.reindex ?_ ?_ ?_ ?_
    . simp only [mapContext, List.map_append, List.map_cons, WorldMap.apply,
        Formula.substitute, Formula.replace]
    . rfl
    . rfl
    . rfl
  | .withR p q =>
    simp only [Tree.check, Tree.hasCut]
    have result := TransportResult.withR (p.transport m) (q.transport m)
    refine result.reindex ?_ ?_ ?_ ?_
    . simp only [mapContext]
    . rfl
    . rfl
    . rfl
  | .plusL p q =>
    simp only [Tree.check, Tree.hasCut]
    have result := TransportResult.plusL (p.transport m) (q.transport m)
    refine result.reindex ?_ ?_ ?_ ?_
    . simp only [mapContext, List.map_cons, WorldMap.apply,
        Formula.substitute, Formula.replace]
    . rfl
    . rfl
    . rfl
  | .cut p q =>
    simp only [Tree.check, Tree.hasCut]
    have result := TransportResult.cut (p.transport m) (q.transport m)
    refine result.reindex ?_ ?_ ?_ ?_
    . simp only [mapContext, List.map_append]
    . rfl
    . simp only [fullMode]
    . rfl
  | .promote p =>
    simp only [Tree.check, Tree.hasCut]
    have result := TransportResult.promote (p.transport m)
    apply result.weakenAcceptance
    intro ok
    simp only [Bool.and_eq_true] at ok |-
    exact .intro ((reusable_iff _).mpr (mapReusable m ((reusable_iff _).mp ok.1))) ok.2
  | .allR p =>
    simp only [Tree.check, Tree.hasCut]
    apply TransportResult.allR
    exact (p.transport (.liftOrdinary _ m)).reindex (mapTermWeakening m _) rfl rfl rfl
  | .allL t p =>
    simp only [Tree.check, Tree.hasCut]
    apply TransportResult.allL (subst m.terms t)
    exact (p.transport m).reindex (by simp only [mapContext, List.map_cons,
      WorldMap.applyInstantiateTerm] <;> rfl) rfl rfl rfl
  | .exR t p =>
    simp only [Tree.check, Tree.hasCut]
    apply TransportResult.exR (subst m.terms t)
    exact (p.transport m).reindex rfl (WorldMap.applyInstantiateTerm _ _ _) rfl rfl
  | .exL (s := s) (g := side) (a := body) p =>
    simp only [Tree.check, Tree.hasCut]
    refine (TransportResult.exL (g := mapContext m side) (c := m.apply c)
      (a := (WorldMap.liftOrdinary s m).apply body) ?_).reindex ?_ rfl rfl rfl
    . refine (p.transport (.liftOrdinary _ m)).reindex ?_ ?_ rfl rfl
      . simp only [mapContext, List.map_cons, weakenTerm, List.map_map, Function.comp_def,
          WorldMap.applyLiftOrdinary]
      . rw [WorldMap.applyLiftOrdinary]
    . simp only [mapContext, List.map_cons, WorldMap.applyExistsTerm]
  | .allPredR p =>
    simp only [Tree.check, Tree.hasCut]
    apply TransportResult.allPredR
    exact (p.transport (.liftPredicate _ m)).reindex (mapPredicateWeakening m _) rfl rfl rfl
  | .allPredL value p =>
    simp only [Tree.check, Tree.hasCut]
    apply TransportResult.allPredL ((m.liftArguments _).apply value)
    exact (p.transport m).reindex (by simp only [mapContext, List.map_cons,
      WorldMap.applyInstantiatePredicate] <;> rfl) rfl rfl rfl
  | .exPredR value p =>
    simp only [Tree.check, Tree.hasCut]
    apply TransportResult.exPredR ((m.liftArguments _).apply value)
    exact (p.transport m).reindex rfl (WorldMap.applyInstantiatePredicate _ _ _) rfl rfl
  | .exPredL (K := K) (g := side) (a := body) p =>
    simp only [Tree.check, Tree.hasCut]
    refine (TransportResult.exPredL (g := mapContext m side) (c := m.apply c)
      (a := (WorldMap.liftPredicate K m).apply body) ?_).reindex ?_ rfl rfl rfl
    . refine (p.transport (.liftPredicate _ m)).reindex ?_ ?_ rfl rfl
      . simp only [mapContext, List.map_cons, weakenPredicate, List.map_map, Function.comp_def,
          WorldMap.applyLiftPredicate]
      . rw [WorldMap.applyLiftPredicate]
    . simp only [mapContext, List.map_cons, WorldMap.applyExistsPredicate]
  | .blockR (s := s) (allowed := allowed) (bodies := bodies) (g := g) p =>
    simp only [Tree.check, Tree.hasCut]
    have result := p.transport (.liftFresh s allowed m)
    have proof := TransportResult.blockR (g := mapContext m g) (bodies := mapContext (.liftFresh s allowed m) bodies)
      (result.reindex (by simp only [mapContext, List.map_append, weakenTerm, List.map_map,
        Function.comp_def, WorldMap.applyLiftFresh]) rfl rfl rfl)
    refine proof.reindex ?_ ?_ rfl rfl
    . simp only [mapContext, List.map_append, List.map_map, Function.comp_def, WorldMap.applyNabla]
    . rw [WorldMap.applyNabla]
  | .blockL (s := s) (allowed := allowed) (bodies := bodies) (g := g) (c := c) p =>
    simp only [Tree.check, Tree.hasCut]
    have result := p.transport (.liftFresh s allowed m)
    have proof := TransportResult.blockL (g := mapContext m g) (bodies := mapContext (.liftFresh s allowed m) bodies)
      (c := m.apply c)
      (result.reindex (by simp only [mapContext, List.map_append, weakenTerm, List.map_map,
        Function.comp_def, WorldMap.applyLiftFresh]) (by rw [WorldMap.applyLiftFresh]) rfl rfl)
    refine proof.reindex ?_ rfl rfl rfl
    simp only [mapContext, List.map_append, List.map_map, Function.comp_def, WorldMap.applyNabla]
  | .factR fact p =>
    simp only [Tree.check, Tree.hasCut]
    let f := fact.world m
    have result := TransportResult.factR (by simpa only [List.map_nil] using f.val) (p.transport m)
    have adjusted := result.weakenAcceptance (b := fact.check && p.check) (by
      intro ok
      simp only [Bool.and_eq_true] at ok |-
      exact .intro (f.property ok.1) ok.2)
    refine adjusted.reindex rfl ?_ rfl rfl
    simp only [WorldMap.apply, Formula.factSubstitute, Formula.factReplace]
  | .factL fact p =>
    simp only [Tree.check, Tree.hasCut]
    have result := TransportResult.factL (fact.substitute m.terms) (p.transport m)
    refine result.reindex ?_ rfl rfl rfl
    simp only [mapContext, List.map_cons, WorldMap.apply, Formula.factSubstitute, Formula.factReplace]
  | .contractFact (g := Gamma) fact p =>
    simp only [Tree.check, Tree.hasCut]
    have result : TransportResult mode k
        (Formula.fact (fact.substitute m.terms) ::
          Formula.fact (fact.substitute m.terms) :: mapContext m Gamma) (m.apply c)
        p.check p.hasCut := by
      refine (p.transport m).reindex ?_ rfl rfl rfl
      simp only [mapContext, List.map_cons, WorldMap.apply, Formula.factSubstitute, Formula.factReplace]
    refine (TransportResult.contractFact (fact.substitute m.terms) result).reindex ?_ rfl rfl rfl
    simp only [mapContext, List.map_cons, WorldMap.apply, Formula.factSubstitute, Formula.factReplace]
  | .facts fact =>
    simp only [Tree.check, Tree.hasCut]
    let f := fact.world m
    have result := (TransportResult.facts (m := mode) f.val).weakenAcceptance f.property
    refine result.reindex ?_ ?_ rfl rfl
    . simp only [mapContext, worldMapFactContext]
    . simp only [WorldMap.apply, Formula.factSubstitute, Formula.factReplace]
  | .absurdFacts (g := rest) (c := target) fact =>
    simp only [Tree.check, Tree.hasCut]
    let f := fact.world m
    have result := (TransportResult.absurdFacts (m := mode) (g := mapContext m rest) (c := m.apply target) f.val).weakenAcceptance f.property
    refine result.reindex ?_ rfl rfl rfl
    simp only [mapContext, List.map_append, worldMapFactContext]
  | .rewrite eq p =>
    simp only [Tree.check, Tree.hasCut]
    let e := eq.world m
    have result := TransportResult.rewrite e.val (p.transport m)
    have adjusted := result.weakenAcceptance (b := eq.check && p.check) (by
      intro ok
      simp only [Bool.and_eq_true] at ok |-
      exact .intro (e.property ok.1) ok.2)
    refine adjusted.reindex ?_ rfl rfl rfl
    simp only [mapContext, List.map_append, worldMapFactContext]
termination_by structural p

theorem Tree.transportAccepted {mode P G} {h : History S N P G} {g c}
    (p : Tree mode h g c) {Q H} {k : History S N Q H} (m : WorldMap h k) (ok : p.check = true) :
    (p.transport m).tree.check = true := (p.transport m).acceptance ok

theorem Tree.transportHasCut {mode P G} {h : History S N P G} {g c}
    (p : Tree mode h g c) {Q H} {k : History S N Q H} (m : WorldMap h k) :
    (p.transport m).tree.hasCut = p.hasCut := (p.transport m).cutEq

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
