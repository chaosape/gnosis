import Lucifer.Inductive.General.Conservativity

namespace Lucifer.Inductive.General

theorem embedReusable {g : Lucifer.Context} (h : Lucifer.Reusable g) :
    Reusable (g.map Formula.embed) := by
  intro a ha
  let .intro b (.intro hb eq) := List.mem_map.mp ha
  let .intro c hc := h hb
  subst b
  exact .intro (Formula.embed c) eq.symm

/-- The extension retains every inference of the original propositional logic. -/
theorem embedDerivation {m g c} (d : Lucifer.Derives m g c) :
    Derives m (g.map Formula.embed) (Formula.embed c) := by
  induction d with
  | id => exact .id
  | exchange p _ ih => exact .exchange (p.map _) ih
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | tensorR _ _ ih1 ih2 =>
    simpa only [List.map_append, Formula.embed] using Derives.tensorR ih1 ih2
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih1 ih2 =>
    simpa only [List.map_append, List.map_cons, Formula.embed] using Derives.lolliL ih1 ih2
  | withR _ _ ih1 ih2 => exact .withR ih1 ih2
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih1 ih2 => exact .plusL ih1 ih2
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote h _ ih => exact .promote (embedReusable h) ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | cut h _ _ ih1 ih2 =>
    simpa only [List.map_append] using Derives.cut h ih1 ih2

theorem conservativeIff {g : Lucifer.Context} {c : Lucifer.Formula} :
    Provable (g.map Formula.embed) (Formula.embed c) <-> Lucifer.CutFree g c :=
  .intro conservativity (fun h => (embedDerivation h).toFull)

end Lucifer.Inductive.General
