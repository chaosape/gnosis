import Lucifer.Nominal.Synchronized.Cut
import Lucifer.Nominal.Linear.Embedding

namespace Lucifer.Nominal.Synchronized
open FirstOrder
variable {N : List Ty}

/-- Every proof of the earlier single-assumption core remains a proof. -/
theorem ofCore {G m} {Gamma : Linear.Context N G} {C : Linear.Formula N G}
    (proof : Linear.Derives m Gamma C) : Derives m Gamma C := by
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
  | cut eq _ _ ih jh => exact .cut eq ih jh

private theorem foSubstituteAppend {G H : List Ty} (sigma : Substitution G H)
    (V W : FirstOrder.Context G) : FirstOrder.substituteContext sigma (V ++ W) =
      FirstOrder.substituteContext sigma V ++ FirstOrder.substituteContext sigma W := List.map_append ..

theorem eraseDerivation {G m} {Gamma : Linear.Context N G} {C : Linear.Formula N G}
    (proof : Derives m Gamma C) : FirstOrder.Derives m (Gamma.map Linear.erase) (Linear.erase C) := by
  induction proof with
  | id => exact .id
  | exchange perm _ ih => exact .exchange (perm.map Linear.erase) ih
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | tensorR _ _ ih jh => simpa only [List.map_append, Linear.erase] using FirstOrder.Derives.tensorR ih jh
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih jh => simpa only [List.map_cons, List.map_append, Linear.erase] using FirstOrder.Derives.lolliL ih jh
  | withR _ _ ih jh => exact .withR ih jh
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih jh => exact .plusL ih jh
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote reusable _ ih => exact .promote (Linear.eraseReusable reusable) ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | allR _ ih => exact .allR (by simpa only [Linear.eraseWeakenContext] using ih)
  | allL _ ih => exact .allL (by simpa only [List.map_cons, Linear.eraseInstantiate, Linear.eraseWeaken] using ih)
  | exR _ ih => exact .exR (by simpa only [Linear.eraseInstantiate, Linear.eraseWeaken] using ih)
  | exL _ ih => exact .exL (by simpa only [List.map_cons, Linear.eraseWeakenContext, Linear.eraseInstantiate, Linear.eraseWeaken] using ih)
  | cut eq _ _ ih jh => simpa only [List.map_append] using FirstOrder.Derives.cut eq ih jh
  | @nablaR G Gamma s allowed A _ ih =>
    have inst := FirstOrder.substituteDerivation ih (instantiateSubstitution s (Linear.defaultTerm s))
    simpa only [Linear.eraseWeakenContext, FirstOrder.instantiateWeakenContext, List.map_cons, Linear.erase, FirstOrder.instantiate] using inst
  | @nablaL G Gamma s allowed A C _ ih =>
    have inst := FirstOrder.substituteDerivation ih (instantiateSubstitution s (Linear.defaultTerm s))
    change FirstOrder.Derives m
      (FirstOrder.instantiate s (Linear.defaultTerm s) (Linear.erase A) ::
        FirstOrder.substituteContext (instantiateSubstitution s (Linear.defaultTerm s))
          ((Linear.weakenContext s Gamma).map Linear.erase))
      (FirstOrder.substituteFormula (instantiateSubstitution s (Linear.defaultTerm s)) (Linear.erase (Linear.weakenFormula s C))) at inst
    simpa only [Linear.eraseWeakenContext, Linear.eraseWeaken, FirstOrder.instantiateWeakenContext,
      FirstOrder.instantiateWeakenFormula, List.map_cons, Linear.erase] using inst
  | @generic G Gamma s allowed A B _ ih =>
    have inst := FirstOrder.substituteDerivation ih (instantiateSubstitution s (Linear.defaultTerm s))
    change FirstOrder.Derives m
      (FirstOrder.instantiate s (Linear.defaultTerm s) (Linear.erase A) ::
        FirstOrder.substituteContext (instantiateSubstitution s (Linear.defaultTerm s))
          ((Linear.weakenContext s Gamma).map Linear.erase))
      (FirstOrder.instantiate s (Linear.defaultTerm s) (Linear.erase B)) at inst
    simpa only [Linear.eraseWeakenContext, FirstOrder.instantiateWeakenContext, List.map_cons, Linear.erase, FirstOrder.instantiate] using inst  | @blockR G Gamma s allowed bodies B _ ih =>
    have inst := FirstOrder.substituteDerivation ih (instantiateSubstitution s (Linear.defaultTerm s))
    rw [List.map_append, Linear.eraseWeakenContext,
      foSubstituteAppend, FirstOrder.instantiateWeakenContext] at inst
    simpa only [List.map_append, List.map_map, Function.comp_def, Linear.erase,
      FirstOrder.substituteContext, FirstOrder.instantiate] using inst
  | @blockL G Gamma s allowed bodies C _ ih =>
    have inst := FirstOrder.substituteDerivation ih (instantiateSubstitution s (Linear.defaultTerm s))
    rw [List.map_append, Linear.eraseWeakenContext, Linear.eraseWeaken,
      foSubstituteAppend, FirstOrder.instantiateWeakenContext,
      FirstOrder.instantiateWeakenFormula] at inst
    simpa only [List.map_append, List.map_map, Function.comp_def, Linear.erase,
      FirstOrder.substituteContext, FirstOrder.instantiate] using inst



/-- Conservativity holds in both modes even with simultaneous opening. -/
theorem conservative {G m} (Gamma : FirstOrder.Context G) (C : FirstOrder.Formula G) :
    Derives m (Gamma.map (Linear.embed (N := N))) (Linear.embed C) <-> FirstOrder.Derives m Gamma C := by
  constructor
  . intro proof
    have old := eraseDerivation proof
    have retract : Function.comp (Linear.erase (N := N)) Linear.embed =
        (id : FirstOrder.Formula G -> FirstOrder.Formula G) := funext Linear.eraseEmbed
    rw [List.map_map, retract, List.map_id, Linear.eraseEmbed] at old
    exact old
  . intro proof
    exact ofCore (Linear.embedDerivation proof)

end Lucifer.Nominal.Synchronized
