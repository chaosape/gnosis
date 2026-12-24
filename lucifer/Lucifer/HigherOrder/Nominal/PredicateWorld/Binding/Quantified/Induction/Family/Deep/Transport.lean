import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Rules
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Atoms

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
variable {S : Signature} {N : List (Ty S.arity)} {G : List (Ty S.arity)}

theorem embedInstantiate {P s} (t : Term S G s) (a : Inductive.Positive.Formula S N (s :: G)) :
    embed (P := P) (Inductive.Positive.instantiate s t a) = (embed a).instantiateTerm t := embedSubstitution a _

theorem embedTest {P} (f : Equational.Fact S N G) :
    embed (P := P) (Inductive.Positive.testFormula f) = .fact f := by cases f <;> rfl

theorem worldOrdinary (w : Equational.World S N G) (s : Ty S.arity) :
    world (Equational.World.ordinary s w) = (world w).ordinary s := rfl

theorem worldFresh (w : Equational.World S N G) (s : Ty S.arity) (allowed : List.Mem s N) :
    world (Equational.World.fresh s allowed w) = (world w).fresh s allowed := rfl

/-- Translate every legacy inference, including cut, into a cut-free proof of
    the deep quantified encoding. Induction uses the core candidate theorem;
    neither legacy cut elimination nor resource semantics is imported. -/
theorem derivation {mode : Mode} {w : Equational.World S N G} {g : Inductive.Positive.Context S N G} {c}
    (p : Inductive.Positive.Derives mode w g c) : AssumedFacts.CutFree (world w) (context g) (embed c) := by
  induction p with
  | id => exact AssumedFacts.identity _
  | exchange perm _ ih => exact AssumedFacts.exchange (perm.map embed) ih
  | oneR => exact AssumedFacts.oneRight
  | oneL _ ih => exact AssumedFacts.oneLeft ih
  | tensorR _ _ ih jh =>
    simpa only [context, List.map_append, embed] using AssumedFacts.tensorRight ih jh
  | tensorL _ ih => exact AssumedFacts.tensorLeft ih
  | lolliR _ ih => exact AssumedFacts.lolliRight ih
  | lolliL _ _ ih jh =>
    simpa only [context, List.map_cons, List.map_append, embed] using AssumedFacts.lolliLeft ih jh
  | withR _ _ ih jh => exact .withR ih jh
  | withL1 _ ih => exact AssumedFacts.withLeft1 ih
  | withL2 _ ih => exact AssumedFacts.withLeft2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih jh => exact AssumedFacts.plusLeft ih jh
  | topR => exact .topR
  | zeroL => exact AssumedFacts.zeroLeft
  | promote r _ ih => exact AssumedFacts.promotion (contextReusable r) ih
  | derelict _ ih => exact AssumedFacts.dereliction ih
  | weaken _ ih => exact AssumedFacts.weakening ih
  | contract _ ih => exact AssumedFacts.contraction ih
  | allR _ ih =>
    apply AssumedFacts.allRight
    simpa only [contextWeaken, worldOrdinary, worldFresh] using ih
  | allL _ ih =>
    apply AssumedFacts.allLeft
    simpa only [context, List.map_cons, embedInstantiate] using ih
  | exR _ ih =>
    apply Quantified.Derives.exR
    simpa only [embedInstantiate] using ih
  | exL _ ih =>
    simp only [Inductive.Positive.instantiate, Inductive.Positive.instantiateWeakenFormula] at ih
    apply AssumedFacts.existsLeft
    simpa only [context, List.map_cons, worldOrdinary, Inductive.Positive.weakenContext,
      List.map_map, Function.comp_def, Inductive.Positive.weakenFormula, embedSubstitution, weakenTerm] using ih
  | nablaR _ ih =>
    apply AssumedFacts.nablaRight
    simpa only [contextWeaken, worldOrdinary, worldFresh] using ih
  | nablaL _ ih =>
    apply AssumedFacts.blockLeft (bs := [_])
    simpa only [worldFresh, List.cons_append, List.nil_append, context, List.map_cons, Inductive.Positive.weakenContext, List.map_map,
      Function.comp_def, Inductive.Positive.weakenFormula, embedSubstitution, weakenTerm] using ih
  | generic _ ih =>
    apply AssumedFacts.blockRight (bs := [_])
    simpa only [worldFresh, List.cons_append, List.nil_append, context, List.map_cons, Inductive.Positive.weakenContext, List.map_map,
      Function.comp_def, Inductive.Positive.weakenFormula, embedSubstitution, weakenTerm] using ih
  | @blockR G w g s allowed bs b _ ih =>
    have opened : AssumedFacts.CutFree ((world w).fresh s allowed) (context bs ++ weakenTerm s (context g)) (embed b) := by
      simpa only [worldFresh, context, List.map_append, Inductive.Positive.weakenContext, List.map_map,
        Function.comp_def, Inductive.Positive.weakenFormula, embedSubstitution, weakenTerm] using ih
    simpa only [context, List.map_append, List.map_map, Function.comp_def, embed] using AssumedFacts.blockRight opened
  | @blockL G w g s allowed bs c _ ih =>
    have opened : AssumedFacts.CutFree ((world w).fresh s allowed) (context bs ++ weakenTerm s (context g))
        ((embed c).substitute (Lucifer.HigherOrder.Quantified.weakeningSubstitution s)) := by
      simpa only [worldFresh, context, List.map_append, Inductive.Positive.weakenContext, List.map_map,
        Function.comp_def, Inductive.Positive.weakenFormula, embedSubstitution, weakenTerm] using ih
    simpa only [context, List.map_append, List.map_map, Function.comp_def, embed] using AssumedFacts.blockLeft opened
  | freshR pf _ ih => exact AssumedFacts.factRight (worldProves pf) ih
  | equalR pf _ ih => exact AssumedFacts.factRight (worldProves pf) ih
  | @freshL G w s t allowed n v g c _ ih => exact AssumedFacts.factLeft (.fresh allowed n v) ih
  | @equalL G w s t u g c _ ih => exact AssumedFacts.factLeft (.equal t u) ih
  | atomEq eq => exact atomCongruence _ _ _ (fun i => worldProves (eq i))
  | testL f _ ih =>
    simp only [context, List.map_cons, embedTest]
    exact AssumedFacts.assumeLeft f ih
  | absurd pf => exact AssumedFacts.absurd (worldInconsistent pf) _ _
  | muR _ ih => exact foldRight _ _ _ ih
  | muL _ related _ ih jh => exact inductionLeft _ _ ih _ _ _ (fun v => worldProves (related v)) jh
  | cut _ _ _ ih jh =>
    simpa only [context, List.map_append] using AssumedFacts.cutAdmissible ih jh

/-- Preserve the requested proof mode after deep translation. -/
theorem derivationMode {mode : Mode} {w : Equational.World S N G} {g : Inductive.Positive.Context S N G} {c}
    (p : Inductive.Positive.Derives mode w g c) : AssumedFacts.Derives mode (world w) (context g) (embed c) :=
  (derivation p).ofCutFree mode

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
