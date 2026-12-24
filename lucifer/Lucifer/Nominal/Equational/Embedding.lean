import Lucifer.Nominal.Equational.Cut
import Lucifer.Nominal.Constraints.TheorySoundness
import Lucifer.Nominal.Constraints.TestFree

namespace Lucifer.Nominal.Equational
open FirstOrder Scoped Constraints Constraints.Theory
variable {N : List Ty}

/-- The previous scoped fragment embeds without changing histories or formulas. -/
theorem ofScoped {G m} {hist : Scoped.History N G} {Gamma : Scoped.Context N G} {C : Scoped.Formula N G}
    (proof : Scoped.Derives m hist Gamma C) : Derives m (World.base hist) Gamma C := by
  induction proof with
  | id => exact .id
  | exchange perm _ ih => exact .exchange perm ih
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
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
  | promote h _ ih => exact .promote h ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | allR _ ih => exact .allR ih
  | allL _ ih => exact .allL ih
  | exR _ ih => exact .exR ih
  | exL _ ih => exact .exL ih
  | nablaR _ ih => exact .nablaR ih
  | nablaL _ ih => exact .nablaL ih
  | generic _ ih => exact .generic ih
  | blockR _ ih => exact .blockR ih
  | blockL _ ih => exact .blockL ih
  | freshR h _ ih => exact .freshR (.history h) ih
  | equalR t _ ih => exact .equalR (.refl t) ih
  | freshL _ ih => exact .freshL ih
  | equalL _ ih => exact .equalL ih
  | cut eq _ _ ih jh => exact .cut eq ih jh

/-- Cut-free proofs of test-free sequents contain no principal test rule.
    Projection therefore needs no interpretation that forgets contradictions. -/
theorem projectTestFree {G} {hist : World N G} {Gamma : Scoped.Context N G} {C : Scoped.Formula N G}
    (proof : CutFree hist Gamma C) : hist.facts = [] -> TestFreeContext Gamma -> TestFree C ->
    Synchronized.CutFree (Gamma.map Scoped.forget) (Scoped.forget C) := by
  induction proof with
  | id => intro empty _ _; exact .id
  | exchange perm _ ih => intro empty h c; exact .exchange (perm.map Scoped.forget) ((ih empty) ((testFreeContextPerm perm).mpr h) c)
  | oneR => intro empty _ _; exact .oneR
  | oneL _ ih => intro empty h c; exact .oneL ((ih empty) h.2 c)
  | tensorR _ _ ih jh =>
    intro empty h c
    have hs := (testFreeContextAppend _ _).mp h
    simpa only [List.map_append, Scoped.forget] using Synchronized.Derives.tensorR ((ih empty) hs.1 c.1) ((jh empty) hs.2 c.2)
  | tensorL _ ih => intro empty h c; exact .tensorL ((ih empty) (.intro h.1.1 (.intro h.1.2 h.2)) c)
  | lolliR _ ih => intro empty h c; exact .lolliR ((ih empty) (.intro c.1 h) c.2)
  | lolliL _ _ ih jh =>
    intro empty h c
    have hs := (testFreeContextAppend _ _).mp h.2
    simpa only [List.map_cons, List.map_append, Scoped.forget] using
      Synchronized.Derives.lolliL ((ih empty) hs.1 h.1.1) ((jh empty) (.intro h.1.2 hs.2) c)
  | withR _ _ ih jh => intro empty h c; exact .withR ((ih empty) h c.1) ((jh empty) h c.2)
  | withL1 _ ih => intro empty h c; exact .withL1 ((ih empty) (.intro h.1.1 h.2) c)
  | withL2 _ ih => intro empty h c; exact .withL2 ((ih empty) (.intro h.1.2 h.2) c)
  | plusR1 _ ih => intro empty h c; exact .plusR1 ((ih empty) h c.1)
  | plusR2 _ ih => intro empty h c; exact .plusR2 ((ih empty) h c.2)
  | plusL _ _ ih jh => intro empty h c; exact .plusL ((ih empty) (.intro h.1.1 h.2) c) ((jh empty) (.intro h.1.2 h.2) c)
  | topR => intro empty _ _; exact .topR
  | zeroL => intro empty _ _; exact .zeroL
  | promote reusable _ ih => intro empty h c; exact .promote (Scoped.forgetReusable reusable) ((ih empty) h c)
  | derelict _ ih => intro empty h c; exact .derelict ((ih empty) h c)
  | weaken _ ih => intro empty h c; exact .weaken ((ih empty) h.2 c)
  | contract _ ih => intro empty h c; exact .contract ((ih empty) (.intro h.1 h) c)
  | allR _ ih =>
    intro empty h c
    exact .allR (by simpa only [Scoped.forgetWeakenContext] using
      ((ih (by simp only [World.ordinary, empty, List.map_nil])) ((testFreeContextWeaken _ _).mpr h) c))
  | allL _ ih =>
    intro empty h c
    have body := (ih empty) (.intro ((testFreeSubstitution _ _).mpr h.1) h.2) c
    exact .allL (by simpa only [List.map_cons, Scoped.forgetInstantiate] using body)
  | exR _ ih =>
    intro empty h c
    exact .exR (by simpa only [Scoped.forgetInstantiate] using (ih empty) h ((testFreeSubstitution _ _).mpr c))
  | @exL G hist Gamma s A C _ ih =>
    intro empty h c
    have hc : TestFree (Scoped.weakenFormula s C) := (testFreeSubstitution _ _).mpr c
    have hb : TestFree (Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s A)) :=
      (testFreeSubstitution _ _).mpr ((testFreeSubstitution _ _).mpr h.1)
    have body := (ih (by simp only [World.ordinary, empty, List.map_nil])) (.intro hb ((testFreeContextWeaken _ _).mpr h.2)) hc
    exact .exL (by simpa only [List.map_cons, Scoped.forgetWeakenContext,
      Scoped.forgetInstantiate, Scoped.forgetWeaken] using body)
  | nablaR _ ih =>
    intro empty h c
    exact .nablaR (by simpa only [Scoped.forgetWeakenContext] using (ih (by simp only [World.fresh, empty, List.map_nil])) ((testFreeContextWeaken _ _).mpr h) c)
  | nablaL _ ih =>
    intro empty h c
    have body := (ih (by simp only [World.fresh, empty, List.map_nil])) (.intro h.1 ((testFreeContextWeaken _ _).mpr h.2)) ((testFreeSubstitution _ _).mpr c)
    exact .nablaL (by simpa only [List.map_cons, Scoped.forgetWeakenContext, Scoped.forgetWeaken] using body)
  | generic _ ih =>
    intro empty h c
    have body := (ih (by simp only [World.fresh, empty, List.map_nil])) (.intro h.1 ((testFreeContextWeaken _ _).mpr h.2)) c
    exact .generic (by simpa only [List.map_cons, Scoped.forgetWeakenContext] using body)
  | blockR _ ih =>
    intro empty h c
    have hs := (testFreeContextAppend _ _).mp h
    have body := (ih (by simp only [World.fresh, empty, List.map_nil])) ((testFreeContextAppend _ _).mpr
      (.intro ((testFreeContextNabla _ _ _).mp hs.1) ((testFreeContextWeaken _ _).mpr hs.2))) c
    rw [List.map_append, Scoped.forgetWeakenContext] at body
    simpa only [List.map_append, List.map_map, Function.comp_def, Scoped.forget] using Synchronized.Derives.blockR body
  | blockL _ ih =>
    intro empty h c
    have hs := (testFreeContextAppend _ _).mp h
    have body := (ih (by simp only [World.fresh, empty, List.map_nil])) ((testFreeContextAppend _ _).mpr
      (.intro ((testFreeContextNabla _ _ _).mp hs.1) ((testFreeContextWeaken _ _).mpr hs.2)))
      ((testFreeSubstitution _ _).mpr c)
    rw [List.map_append, Scoped.forgetWeakenContext, Scoped.forgetWeaken] at body
    simpa only [List.map_append, List.map_map, Function.comp_def, Scoped.forget] using Synchronized.Derives.blockL body
  | freshR => intro empty _ no; exact no.elim
  | equalR => intro empty _ no; exact no.elim
  | freshL => intro empty h _; exact h.1.elim
  | equalL => intro empty h _; exact h.1.elim
  | atomEq related =>
    intro empty h c
    have same : _ = _ := funext (fun i => equalityEmpty.mp (by simpa only [World.Proves, empty] using related i))
    cases same
    exact .id
  | testL f => intro empty h c; cases f <;> exact h.1.elim
  | absurd p =>
    intro empty h c
    exact (emptyConsistent _ (by simpa only [World.Inconsistent, empty] using p)).elim
  | cut eq => cases eq

theorem conservative {G} (hist : Scoped.History N G) (Gamma : Linear.Context N G) (C : Linear.Formula N G) :
    Provable (World.base hist) (Gamma.map Scoped.embed) (Scoped.embed C) <-> Synchronized.Provable Gamma C := by
  constructor
  . intro proof
    have projected := projectTestFree (cutElimination proof) rfl (testFreeEmbedContext Gamma) (testFreeEmbed C)
    have retract : Function.comp (Scoped.forget (N := N)) Scoped.embed = (id : Linear.Formula N G -> Linear.Formula N G) :=
      funext Scoped.forgetEmbed
    rw [List.map_map, retract, List.map_id, Scoped.forgetEmbed] at projected
    exact projected.ofCutFree .full
  . intro proof
    exact ofScoped (Scoped.embedDerivation proof hist)

end Lucifer.Nominal.Equational
