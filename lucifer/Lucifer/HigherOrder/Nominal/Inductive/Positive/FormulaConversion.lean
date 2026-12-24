import Lucifer.HigherOrder.Nominal.Inductive.Positive.FormulaRelation

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Equational
open Scoped (freshTerm)
open Lucifer.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N G H : List (Ty S.arity)}

/-- Pointwise context congruence retains order and multiplicity. Exchange
    is handled separately by a permutation of these same occurrences. -/
inductive ContextEqual (w : World S N G) : Context S N G -> Context S N G -> Prop where
  | nil : ContextEqual w [] []
  | cons {a b g d} : FormulaEqual w a b -> ContextEqual w g d -> ContextEqual w (a :: g) (b :: d)

namespace ContextEqual
variable {w : World S N G} {g d e : Context S N G}

theorem refl (w : World S N G) (g : Context S N G) : ContextEqual w g g := by
  induction g with
  | nil => exact .nil
  | cons a g ih => exact .cons (FormulaEqual.refl w a) ih

theorem length (h : ContextEqual w g d) : g.length = d.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (fun n => n + 1) ih

theorem transport (h : ContextEqual w g d) {v : World S N H} (map : World.Map w v) :
    ContextEqual v (substituteContext map.terms g) (substituteContext map.terms d) := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (ha.transport map) ih

theorem append {g' d'} (h : ContextEqual w g d) (k : ContextEqual w g' d') :
    ContextEqual w (g ++ g') (d ++ d') := by
  induction h with
  | nil => exact k
  | cons ha _ ih => exact .cons ha ih

theorem split (h : ContextEqual w (g ++ d) e) :
    exists g' d', e = g' ++ d' /\ ContextEqual w g g' /\ ContextEqual w d d' := by
  induction g generalizing e with
  | nil => exact .intro [] (.intro e (.intro rfl (.intro .nil h)))
  | cons a g ih =>
    cases h with
    | cons ha h =>
      let .intro g' (.intro d' (.intro eq (.intro hg hd))) := ih h
      subst eq
      exact .intro (_ :: g') (.intro d' (.intro rfl (.intro (.cons ha hg) hd)))

theorem permute (p : g.Perm d) (h : ContextEqual w d e) :
    exists f, ContextEqual w g f /\ f.Perm e := by
  induction p generalizing e with
  | nil => cases h; exact .intro [] (.intro .nil .nil)
  | cons a p ih =>
    cases h with
    | cons ha h =>
      let .intro f (.intro hf pf) := ih h
      exact .intro (_ :: f) (.intro (.cons ha hf) (.cons _ pf))
  | swap a b g =>
    cases h with
    | cons ha h =>
      cases h with
      | cons hb h => exact .intro _ (.intro (.cons hb (.cons ha h)) (.swap _ _ _))
  | trans _ _ ih jh =>
    let .intro f (.intro hf pf) := jh h
    let .intro k (.intro hk pk) := ih hf
    exact .intro k (.intro hk (pk.trans pf))

theorem reusable (h : ContextEqual w g d) (reuse : Reusable g) : Reusable d := by
  induction h with
  | nil => intro a mem; cases mem
  | @cons a b g d ha _ ih =>
    have head := reuse a (.head _)
    let .intro body eq := head
    subst a
    cases ha with
    | bang ha =>
      intro c mem
      cases mem with
      | head => exact .intro _ rfl
      | tail _ mem => exact ih (fun a h => reuse a (.tail _ h)) c mem

theorem nabla {s} (allowed : List.Mem s N) {bodies : Context S N (s :: G)}
    (h : ContextEqual w (bodies.map (Formula.nabla s allowed)) d) :
    exists bodies', d = bodies'.map (Formula.nabla s allowed) /\
      ContextEqual (w.fresh s allowed) bodies bodies' := by
  induction bodies generalizing d with
  | nil => cases h; exact .intro [] (.intro rfl .nil)
  | cons a bodies ih =>
    cases h with
    | cons ha hd =>
      cases ha with
      | nabla ha =>
        let .intro bodies' (.intro eq hb) := ih hd
        subst eq
        exact .intro (_ :: bodies') (.intro rfl (.cons ha hb))

end ContextEqual

/-- Assuming a congruent test supplies exactly the original test after
    substitution. It changes the reusable fact theory, not linear resources. -/
theorem congruentAssumption {w : World S N G} {v : World S N H} (map : World.Map w v)
    (f : Fact S N G) {a : Formula S N H}
    (h : FormulaEqual v (substituteFormula map.terms (testFormula f)) a) :
    exists f', a = testFormula f' /\
      exists lifted : World.Map (w.assume f) (v.assume f'), @Eq (Substitution S G H) lifted.terms map.terms := by
  cases f with
  | equal t u =>
    cases h with
    | equal ht hu =>
      refine .intro (.equal _ _) (.intro rfl (.intro { scope := map.scope, facts := ?_ } rfl))
      intro f mem
      cases mem with
      | head =>
        exact .trans (ht.weaken (fun _ mem => .tail _ mem))
          (.trans (.hyp (.head _)) (.symm (hu.weaken (fun _ mem => .tail _ mem))))
      | tail _ mem => exact (map.facts f mem).weaken (fun _ mem => .tail _ mem)
  | fresh allowed n value =>
    cases h with
    | fresh hn hv =>
      refine .intro (.fresh allowed _ _) (.intro rfl (.intro { scope := map.scope, facts := ?_ } rfl))
      intro f mem
      cases mem with
      | head =>
        exact .freshCongr (.symm (hn.weaken (fun _ mem => .tail _ mem)))
          (.symm (hv.weaken (fun _ mem => .tail _ mem))) (.hyp (.head _))
      | tail _ mem => exact (map.facts f mem).weaken (fun _ mem => .tail _ mem)

private theorem contextCons (sigma : Substitution S G H) (a : Formula S N G) (g : Context S N G) :
    substituteContext sigma (a :: g) = substituteFormula sigma a :: substituteContext sigma g := rfl

private theorem contextIdentity (g : Context S N G) : substituteContext (identitySubstitution G) g = g := by
  induction g with
  | nil => rfl
  | cons a g ih => rw [contextCons, substituteFormulaIdentity, ih]

private theorem contextDropOrdinary (w : World S N G) (s : Ty S.arity) (g : Context S N G) :
    substituteContext (World.Map.dropOrdinary s w).terms g = weakenContext s g := rfl

private theorem contextAppend (sigma : Substitution S G H) (g d : Context S N G) :
    substituteContext sigma (g ++ d) = substituteContext sigma g ++ substituteContext sigma d := List.map_append

private theorem mapAppend (sigma : Substitution S G H) (g d : Context S N G) :
    List.map (substituteFormula sigma) (List.append g d) =
      substituteContext sigma g ++ substituteContext sigma d := List.map_append

private theorem contextFresh {w : World S N G} {g d : Context S N G}
    (h : ContextEqual w g d) (s : Ty S.arity) (allowed : List.Mem s N) :
    ContextEqual (w.fresh s allowed) (weakenContext s g) (weakenContext s d) :=
  h.transport (World.Map.dropFresh s allowed w)

private theorem formulaFresh {w : World S N G} {a b : Formula S N G}
    (h : FormulaEqual w a b) (s : Ty S.arity) (allowed : List.Mem s N) :
    FormulaEqual (w.fresh s allowed) (weakenFormula s a) (weakenFormula s b) :=
  h.transport (World.Map.dropFresh s allowed w)

/-- Congruence conversion is structural in the given derivation. A legal
    world substitution is generalized in the induction so that test-left
    can replace its assumed fact without invoking cut or restarting the
    induction on a transformed proof. Both resource contexts are related
    occurrence by occurrence. Existing cuts are preserved in full mode. -/
theorem convertDerivation {m : Mode} {w : World S N G} {g : Context S N G}
    {c : Formula S N G} (p : Derives m w g c) :
    forall {H} {v : World S N H} (map : World.Map w v)
      {d : Context S N H} {c' : Formula S N H},
      ContextEqual v (substituteContext map.terms g) d ->
      FormulaEqual v (substituteFormula map.terms c) c' -> Derives m v d c' := by
  induction p with
  | id =>
    intro H v map d c' hg hc
    cases hg with
    | cons ha ht => cases ht; exact (ha.symm.trans hc).derives.ofCutFree m
  | exchange perm _ ih =>
    intro H v map d c' hg hc
    let .intro e (.intro he pe) := ContextEqual.permute (perm.map _) hg
    exact .exchange pe (ih map he hc)
  | oneR =>
    intro H v map d c' hg hc
    cases hg; cases hc; exact .oneR
  | oneL _ ih =>
    intro H v map d c' hg hc
    cases hg with
    | cons ha ht => cases ha; exact .oneL (ih map ht hc)
  | tensorR _ _ ih jh =>
    intro H v map d c' hg hc
    rw [substituteContext, List.map_append] at hg
    let .intro e (.intro f (.intro eq (.intro he hf))) := hg.split
    subst d
    cases hc with
    | tensor ha hb => exact .tensorR (ih map he ha) (jh map hf hb)
  | tensorL _ ih =>
    intro H v map d c' hg hc
    cases hg with
    | cons hab ht => cases hab with
      | tensor ha hb => exact .tensorL (ih map (.cons ha (.cons hb ht)) hc)
  | lolliR _ ih =>
    intro H v map d c' hg hc
    cases hc with
    | lolli ha hb => exact .lolliR (ih map (.cons ha hg) hb)
  | lolliL _ _ ih jh =>
    intro H v map d c' hg hc
    cases hg with
    | cons hab ht =>
      cases hab with
      | lolli ha hb =>
        rw [mapAppend] at ht
        let .intro e (.intro f (.intro eq (.intro he hf))) := ht.split
        subst eq
        exact .lolliL (ih map he ha) (jh map (.cons hb hf) hc)
  | withR _ _ ih jh =>
    intro H v map d c' hg hc
    cases hc with
    | conj ha hb => exact .withR (ih map hg ha) (jh map hg hb)
  | withL1 _ ih =>
    intro H v map d c' hg hc
    cases hg with
    | cons hab ht => cases hab with
      | conj ha _ => exact .withL1 (ih map (.cons ha ht) hc)
  | withL2 _ ih =>
    intro H v map d c' hg hc
    cases hg with
    | cons hab ht => cases hab with
      | conj _ hb => exact .withL2 (ih map (.cons hb ht) hc)
  | plusR1 _ ih =>
    intro H v map d c' hg hc
    cases hc with
    | plus ha _ => exact .plusR1 (ih map hg ha)
  | plusR2 _ ih =>
    intro H v map d c' hg hc
    cases hc with
    | plus _ hb => exact .plusR2 (ih map hg hb)
  | plusL _ _ ih jh =>
    intro H v map d c' hg hc
    cases hg with
    | cons hab ht => cases hab with
      | plus ha hb => exact .plusL (ih map (.cons ha ht) hc) (jh map (.cons hb ht) hc)
  | topR => intro H v map d c' hg hc; cases hc; exact .topR
  | zeroL =>
    intro H v map d c' hg hc
    cases hg with
    | cons ha ht => cases ha; exact .zeroL
  | promote reuse _ ih =>
    intro H v map d c' hg hc
    cases hc with
    | bang ha => exact .promote (hg.reusable (reusableSubstitute map.terms reuse)) (ih map hg ha)
  | derelict _ ih =>
    intro H v map d c' hg hc
    cases hg with
    | cons ha ht => cases ha with
      | bang ha => exact .derelict (ih map (.cons ha ht) hc)
  | weaken _ ih =>
    intro H v map d c' hg hc
    cases hg with
    | cons ha ht => cases ha; exact .weaken (ih map ht hc)
  | contract _ ih =>
    intro H v map d c' hg hc
    cases hg with
    | cons ha ht => cases ha with
      | bang ha => exact .contract (ih map (.cons (.bang ha) (.cons (.bang ha) ht)) hc)
  | allR _ ih =>
    intro H v map d c' hg hc
    cases hc with
    | all ha =>
      apply Derives.allR
      apply ih (.liftOrdinary _ map) _ ha
      simpa only [World.Map.liftOrdinaryTerms, substituteWeakeningContext, contextDropOrdinary] using
        hg.transport (World.Map.dropOrdinary _ v)
  | @allL _ _ _ _ _ t _ _ ih =>
    intro H v map d c' hg hc
    cases hg with
    | cons ha ht => cases ha with
      | all ha =>
        apply Derives.allL (t := subst map.terms t)
        apply ih map (.cons _ ht) hc
        rw [substituteInstantiate]
        exact ha.transport (World.instantiate v (subst map.terms t))
  | @exR _ _ _ _ _ t _ ih =>
    intro H v map d c' hg hc
    cases hc with
    | ex ha =>
      apply Derives.exR (t := subst map.terms t)
      apply ih map hg
      rw [substituteInstantiate]
      exact ha.transport (World.instantiate v (subst map.terms t))
  | @exL _ _ _ s _ _ _ ih =>
    intro H v map d c' hg hc
    cases hg with
    | cons ha ht => cases ha with
      | ex ha =>
        apply Derives.exL
        apply ih (.liftOrdinary s map)
        rotate_left
        . simp only [World.Map.liftOrdinaryTerms, substituteWeakeningCommutes]
          exact hc.transport (World.Map.dropOrdinary s v)
        simp only [World.Map.liftOrdinaryTerms, contextCons, instantiate,
          instantiateWeakenFormula, substituteWeakeningContext]
        have context := ht.transport (World.Map.dropOrdinary s v)
        rw [contextDropOrdinary, contextDropOrdinary] at context
        simpa only [substituteContext] using ContextEqual.cons ha context
  | nablaR _ ih =>
    intro H v map d c' hg hc
    cases hc with
    | nabla ha =>
      apply Derives.nablaR
      apply ih (.liftFresh _ _ map) _ ha
      simpa only [World.Map.liftFreshTerms, substituteWeakeningContext] using
        contextFresh hg _ _
  | nablaL _ ih =>
    intro H v map d c' hg hc
    cases hg with
    | cons ha ht => cases ha with
      | nabla ha =>
        apply Derives.nablaL
        apply ih (.liftFresh _ _ map)
        rotate_left
        . simpa only [World.Map.liftFreshTerms, substituteWeakeningCommutes] using
            formulaFresh hc _ _
        simp only [World.Map.liftFreshTerms, contextCons, substituteWeakeningContext]
        simpa only [substituteContext] using ContextEqual.cons ha (contextFresh ht _ _)
  | generic _ ih =>
    intro H v map d c' hg hc
    cases hg with
    | cons ha ht => cases ha with
      | nabla ha => cases hc with
        | nabla hb =>
          apply Derives.generic
          apply ih (.liftFresh _ _ map) _ hb
          simp only [World.Map.liftFreshTerms, contextCons, substituteWeakeningContext]
          simpa only [substituteContext] using ContextEqual.cons ha (contextFresh ht _ _)
  | blockR _ ih =>
    intro H v map d c' hg hc
    rw [substituteContext, List.map_append] at hg
    let .intro e (.intro f (.intro eq (.intro he hf))) := hg.split
    subst d
    rw [<- substituteContext, substituteNablaContext] at he
    let .intro bodies (.intro eq hb) := he.nabla _
    subst e
    cases hc with
    | nabla hc =>
      apply Derives.blockR
      apply ih (.liftFresh _ _ map) _ hc
      simp only [World.Map.liftFreshTerms, contextAppend, substituteWeakeningContext]
      simpa only [substituteContext] using hb.append (contextFresh hf _ _)
  | blockL _ ih =>
    intro H v map d c' hg hc
    rw [substituteContext, List.map_append] at hg
    let .intro e (.intro f (.intro eq (.intro he hf))) := hg.split
    subst d
    rw [<- substituteContext, substituteNablaContext] at he
    let .intro bodies (.intro eq hb) := he.nabla _
    subst e
    apply Derives.blockL
    apply ih (.liftFresh _ _ map)
    rotate_left
    . simpa only [World.Map.liftFreshTerms, substituteWeakeningCommutes] using
        formulaFresh hc _ _
    simp only [World.Map.liftFreshTerms, contextAppend, substituteWeakeningContext]
    simpa only [substituteContext] using hb.append (contextFresh hf _ _)
  | freshR fact _ ih =>
    intro H v map d c' hg hc
    cases hc with
    | fresh hn hv => exact .freshR (.freshCongr hn hv (map.transport fact)) (ih map hg .one)
  | equalR fact _ ih =>
    intro H v map d c' hg hc
    cases hc with
    | equal ht hu => exact .equalR (.trans (.symm ht) (.trans (map.transport fact) hu)) (ih map hg .one)
  | freshL _ ih =>
    intro H v map d c' hg hc
    cases hg with
    | cons ha ht => cases ha; exact .freshL (ih map ht hc)
  | equalL _ ih =>
    intro H v map d c' hg hc
    cases hg with
    | cons ha ht => cases ha; exact .equalL (ih map ht hc)
  | atomEq fact =>
    intro H v map d c' hg hc
    cases hg with
    | cons ha ht =>
      cases ht
      cases ha with
      | atom ha => cases hc with
        | atom hc => exact .atomEq (fun i => .trans (.symm (ha i)) (.trans (map.transport (fact i)) (hc i)))
  | testL f _ ih =>
    intro H v map d c' hg hc
    cases hg with
    | cons ha ht =>
      let .intro f' (.intro eq (.intro lifted eqTerms)) := congruentAssumption map f ha
      subst eq
      apply Derives.testL f'
      apply ih lifted
      . rw [eqTerms]
        have result := ht.transport (World.Map.addFact v f')
        change ContextEqual (v.assume f') (substituteContext (identitySubstitution H) (substituteContext map.terms _))
          (substituteContext (identitySubstitution H) _) at result
        simpa only [contextIdentity] using result
      . rw [eqTerms]
        have result := hc.transport (World.Map.addFact v f')
        simpa only [World.Map.terms, World.Map.addFact, Scoped.History.Map.terms,
          substituteFormulaIdentity] using result
  | absurd no => intro H v map d c' hg hc; exact .absurd (map.inconsistent no)
  | muR _ ih =>
    intro H v map d c' hg hc
    let .intro targetArgs (.intro eq related) := FormulaEqual.muCases hc
    subst c'
    apply Derives.muR
    apply ih map hg
    rw [substituteFormulaComposition]
    exact FormulaEqual.instances _ v _ _ related
  | muL step related _ _ ih =>
    intro H v map d c' hg hc
    cases hg with
    | cons ha ht =>
      let .intro targetArgs (.intro eq equalArgs) := FormulaEqual.muCases ha
      subst eq
      apply Derives.muL step
      . intro r z
        exact .trans (.symm (equalArgs z)) (map.transport (related z))
      . apply ih map _ hc
        apply ContextEqual.cons _ ht
        rw [substituteFormulaComposition]
        exact FormulaEqual.refl v _
  | cut eq _ _ ih jh =>
    intro H v map d c' hg hc
    rw [substituteContext, List.map_append] at hg
    let .intro e (.intro f (.intro split (.intro he hf))) := hg.split
    subst d
    exact .cut eq (ih map he (FormulaEqual.refl v _)) (jh map (.cons (FormulaEqual.refl v _) hf) hc)

/-- Arbitrary cut-free proofs may change congruent assumptions and conclusion
    without any new cuts. Linear multiplicities are unchanged. -/
theorem convertCutFree {w : World S N G} {g d : Context S N G} {a b : Formula S N G}
    (p : CutFree w g a) (context : ContextEqual w g d) (conclusion : FormulaEqual w a b) :
    CutFree w d b := by
  apply convertDerivation p (World.Map.id w)
  . change ContextEqual w (substituteContext (identitySubstitution G) g) d
    rw [contextIdentity]
    exact context
  . simpa only [World.Map.terms, World.Map.id, Scoped.History.Map.terms,
      substituteFormulaIdentity] using conclusion

end Lucifer.HigherOrder.Nominal.Inductive.Positive
