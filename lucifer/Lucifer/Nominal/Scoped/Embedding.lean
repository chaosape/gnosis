import Lucifer.Nominal.Scoped.Cut
import Lucifer.Nominal.Synchronized.Cut

namespace Lucifer.Nominal.Scoped
open FirstOrder
variable {N : List Ty}

/-- Embed the existing generic connective syntax, preserving every binder. -/
def embed {G} : Linear.Formula N G -> Formula N G
  | .atom p args => .atom p args
  | .one => .one
  | .tensor A B => .tensor (embed A) (embed B)
  | .lolli A B => .lolli (embed A) (embed B)
  | .conj A B => .conj (embed A) (embed B)
  | .plus A B => .plus (embed A) (embed B)
  | .top => .top
  | .zero => .zero
  | .bang A => .bang (embed A)
  | .all s A => .all s (embed A)
  | .ex s A => .ex s (embed A)
  | .nabla s allowed A => .nabla s allowed (embed A)

/-- Forgetting a resource-neutral test is a syntactic proof projection, not
    its interpretation. The test's proof still pays for its linear context. -/
def forget {G} : Formula N G -> Linear.Formula N G
  | .atom p args => .atom p args
  | .equal _ _ | .fresh _ _ _ _ | .one => .one
  | .tensor A B => .tensor (forget A) (forget B)
  | .lolli A B => .lolli (forget A) (forget B)
  | .conj A B => .conj (forget A) (forget B)
  | .plus A B => .plus (forget A) (forget B)
  | .top => .top
  | .zero => .zero
  | .bang A => .bang (forget A)
  | .all s A => .all s (forget A)
  | .ex s A => .ex s (forget A)
  | .nabla s allowed A => .nabla s allowed (forget A)

theorem forgetEmbed {G} (A : Linear.Formula N G) : forget (embed A) = A := by
  induction A <;> simp_all only [embed, forget]

theorem embedSubstitution {G H} (sigma : Substitution G H) (A : Linear.Formula N G) :
    embed (Linear.substituteFormula sigma A) = substituteFormula sigma (embed A) := by
  induction A generalizing H <;> simp_all only [embed, Linear.substituteFormula, substituteFormula]

theorem forgetSubstitution {G H} (sigma : Substitution G H) (A : Formula N G) :
    forget (substituteFormula sigma A) = Linear.substituteFormula sigma (forget A) := by
  induction A generalizing H <;> simp_all only [forget, Linear.substituteFormula, substituteFormula]

theorem embedWeaken {G} (s : Ty) (A : Linear.Formula N G) :
    embed (Linear.weakenFormula s A) = weakenFormula s (embed A) := embedSubstitution _ _
theorem forgetWeaken {G} (s : Ty) (A : Formula N G) :
    forget (weakenFormula s A) = Linear.weakenFormula s (forget A) := forgetSubstitution _ _
theorem embedInstantiate {G} (s : Ty) (t : Term G s) (A : Linear.Formula N (s :: G)) :
    embed (Linear.instantiate s t A) = instantiate s t (embed A) := embedSubstitution _ _
theorem forgetInstantiate {G} (s : Ty) (t : Term G s) (A : Formula N (s :: G)) :
    forget (instantiate s t A) = Linear.instantiate s t (forget A) := forgetSubstitution _ _

theorem embedWeakenContext {G} (s : Ty) (Gamma : Linear.Context N G) :
    (Linear.weakenContext s Gamma).map embed = weakenContext s (Gamma.map embed) := by
  simp only [weakenContext, Linear.weakenContext, List.map_map]
  exact List.map_congr_left (fun A _ => embedWeaken s A)
theorem forgetWeakenContext {G} (s : Ty) (Gamma : Context N G) :
    (weakenContext s Gamma).map forget = Linear.weakenContext s (Gamma.map forget) := by
  simp only [weakenContext, Linear.weakenContext, List.map_map]
  exact List.map_congr_left (fun A _ => forgetWeaken s A)

theorem embedReusable {G} {Gamma : Linear.Context N G} (h : Linear.Reusable Gamma) :
    Reusable (Gamma.map embed) := by
  intro A mem
  let .intro B (.intro member same) := List.mem_map.mp mem
  subst A
  let .intro C eq := h B member
  subst B
  exact .intro (embed C) rfl
theorem forgetReusable {G} {Gamma : Context N G} (h : Reusable Gamma) :
    Linear.Reusable (Gamma.map forget) := by
  intro A mem
  let .intro B (.intro member same) := List.mem_map.mp mem
  subst A
  let .intro C eq := h B member
  subst B
  exact .intro (forget C) rfl

theorem embedDerivation {G m} {Gamma : Linear.Context N G} {C : Linear.Formula N G}
    (proof : Synchronized.Derives m Gamma C) (hist : History N G) :
    Derives m hist (Gamma.map embed) (embed C) := by
  induction proof with
  | id => exact .id
  | exchange perm _ ih => exact .exchange (perm.map embed) (ih hist)
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL (ih hist)
  | tensorR _ _ ih jh => simpa only [List.map_append, embed] using Derives.tensorR (ih hist) (jh hist)
  | tensorL _ ih => exact .tensorL (ih hist)
  | lolliR _ ih => exact .lolliR (ih hist)
  | lolliL _ _ ih jh => simpa only [List.map_cons, List.map_append, embed] using Derives.lolliL (ih hist) (jh hist)
  | withR _ _ ih jh => exact .withR (ih hist) (jh hist)
  | withL1 _ ih => exact .withL1 (ih hist)
  | withL2 _ ih => exact .withL2 (ih hist)
  | plusR1 _ ih => exact .plusR1 (ih hist)
  | plusR2 _ ih => exact .plusR2 (ih hist)
  | plusL _ _ ih jh => exact .plusL (ih hist) (jh hist)
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote reusable _ ih => exact .promote (embedReusable reusable) (ih hist)
  | derelict _ ih => exact .derelict (ih hist)
  | weaken _ ih => exact .weaken (ih hist)
  | contract _ ih => exact .contract (ih hist)
  | allR _ ih => exact .allR (by simpa only [embedWeakenContext] using (ih (.ordinary _ hist)))
  | allL _ ih => exact .allL (by simpa only [List.map_cons, embedInstantiate] using (ih hist))
  | exR _ ih => exact .exR (by simpa only [embedInstantiate] using (ih hist))
  | exL _ ih => exact .exL (by simpa only [List.map_cons, embedWeakenContext, embedInstantiate, embedWeaken] using (ih (.ordinary _ hist)))
  | nablaR _ ih => exact .nablaR (by simpa only [embedWeakenContext] using (ih (.fresh _ _ hist)))
  | nablaL _ ih => exact .nablaL (by simpa only [List.map_cons, embedWeakenContext, embedWeaken] using (ih (.fresh _ _ hist)))
  | generic _ ih => exact .generic (by simpa only [List.map_cons, embedWeakenContext] using (ih (.fresh _ _ hist)))
  | @blockR G Gamma s allowed bodies B _ ih =>
    have body := ih (.fresh s allowed hist)
    rw [List.map_append, embedWeakenContext] at body
    simpa only [List.map_append, List.map_map, Function.comp_def, embed] using Derives.blockR body
  | @blockL G Gamma s allowed bodies C _ ih =>
    have body := ih (.fresh s allowed hist)
    rw [List.map_append, embedWeakenContext, embedWeaken] at body
    simpa only [List.map_append, List.map_map, Function.comp_def, embed] using Derives.blockL body
  | cut eq _ _ ih jh => simpa only [List.map_append] using Derives.cut eq (ih hist) (jh hist)

theorem forgetDerivation {G m} {hist : History N G} {Gamma : Context N G} {C : Formula N G}
    (proof : Derives m hist Gamma C) : Synchronized.Derives m (Gamma.map forget) (forget C) := by
  induction proof with
  | id => exact .id
  | exchange perm _ ih => exact .exchange (perm.map forget) ih
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | tensorR _ _ ih jh => simpa only [List.map_append, forget] using Synchronized.Derives.tensorR ih jh
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih jh => simpa only [List.map_cons, List.map_append, forget] using Synchronized.Derives.lolliL ih jh
  | withR _ _ ih jh => exact .withR ih jh
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih jh => exact .plusL ih jh
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote reusable _ ih => exact .promote (forgetReusable reusable) ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | allR _ ih => exact .allR (by simpa only [forgetWeakenContext] using ih)
  | allL _ ih => exact .allL (by simpa only [List.map_cons, forgetInstantiate] using ih)
  | exR _ ih => exact .exR (by simpa only [forgetInstantiate] using ih)
  | exL _ ih => exact .exL (by simpa only [List.map_cons, forgetWeakenContext, forgetInstantiate, forgetWeaken] using ih)
  | nablaR _ ih => exact .nablaR (by simpa only [forgetWeakenContext] using ih)
  | nablaL _ ih => exact .nablaL (by simpa only [List.map_cons, forgetWeakenContext, forgetWeaken] using ih)
  | generic _ ih => exact .generic (by simpa only [List.map_cons, forgetWeakenContext] using ih)
  | blockR _ ih =>
    have body := ih
    rw [List.map_append, forgetWeakenContext] at body
    simpa only [List.map_append, List.map_map, Function.comp_def, forget] using Synchronized.Derives.blockR body
  | blockL _ ih =>
    have body := ih
    rw [List.map_append, forgetWeakenContext, forgetWeaken] at body
    simpa only [List.map_append, List.map_map, Function.comp_def, forget] using Synchronized.Derives.blockL body
  | cut eq _ _ ih jh => simpa only [List.map_append] using Synchronized.Derives.cut eq ih jh
  | freshR _ _ ih => exact ih
  | equalR _ _ ih => exact ih
  | freshL _ ih => exact .oneL ih
  | equalL _ ih => exact .oneL ih

theorem conservative {G m} (hist : History N G) (Gamma : Linear.Context N G) (C : Linear.Formula N G) :
    Derives m hist (Gamma.map embed) (embed C) <-> Synchronized.Derives m Gamma C := by
  constructor
  . intro proof
    have result := forgetDerivation proof
    have retract : Function.comp (forget (N := N)) embed = (id : Linear.Formula N G -> Linear.Formula N G) :=
      funext forgetEmbed
    rw [List.map_map, retract, List.map_id, forgetEmbed] at result
    exact result
  . intro proof
    exact embedDerivation proof hist

end Lucifer.Nominal.Scoped
