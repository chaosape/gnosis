import Lucifer.Nominal.Linear.Cut

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}

/-- The original first-order syntax embeds without changing any connective. -/
def embed {G : List Ty} : FirstOrder.Formula G -> Formula N G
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

def defaultTerm {G : List Ty} (s : Ty) : Term G s :=
  .apply {arity := 0, domain := Fin.elim0, result := s} (fun i => nomatch i)

/-- A syntactic retraction, not the meaning of nabla. It forgets a generic
    binder by a fixed closed instance. No history-sensitive constraints are
    present in this calculus. -/
def erase {G : List Ty} : Formula N G -> FirstOrder.Formula G
  | .atom p args => .atom p args
  | .one => .one
  | .tensor A B => .tensor (erase A) (erase B)
  | .lolli A B => .lolli (erase A) (erase B)
  | .conj A B => .conj (erase A) (erase B)
  | .plus A B => .plus (erase A) (erase B)
  | .top => .top
  | .zero => .zero
  | .bang A => .bang (erase A)
  | .all s A => .all s (erase A)
  | .ex s A => .ex s (erase A)
  | .nabla s _ A => FirstOrder.instantiate s (defaultTerm s) (erase A)

theorem defaultTermSubstitution {G H} (sigma : Substitution G H) (s : Ty) :
    substitute sigma (defaultTerm s) = defaultTerm s := by
  unfold defaultTerm substitute
  congr 1
  funext i
  exact Fin.elim0 i

theorem eraseEmbed {G} (A : FirstOrder.Formula G) : erase (embed (N := N) A) = A := by
  induction A <;> simp_all only [embed, erase]

theorem embedSubstitution {G H} (sigma : Substitution G H) (A : FirstOrder.Formula G) :
    embed (N := N) (FirstOrder.substituteFormula sigma A) = substituteFormula sigma (embed A) := by
  induction A generalizing H <;> simp_all only [embed, FirstOrder.substituteFormula, substituteFormula]

theorem eraseSubstitution {G H} (sigma : Substitution G H) (A : Formula N G) :
    erase (substituteFormula sigma A) = FirstOrder.substituteFormula sigma (erase A) := by
  induction A generalizing H with
  | atom | one | top | zero => rfl
  | tensor A B ih jh | lolli A B ih jh | conj A B ih jh | plus A B ih jh =>
    simp only [substituteFormula, erase, FirstOrder.substituteFormula, ih, jh]
  | bang A ih | all s A ih | ex s A ih =>
    simp only [substituteFormula, erase, FirstOrder.substituteFormula, ih]
  | nabla s allowed A ih =>
    simp only [substituteFormula, erase, ih, FirstOrder.substituteInstantiate, defaultTermSubstitution]

theorem eraseWeaken {G} (s : Ty) (A : Formula N G) :
    erase (weakenFormula s A) = FirstOrder.weakenFormula s (erase A) := eraseSubstitution _ _

theorem eraseInstantiate {G} (s : Ty) (t : Term G s) (A : Formula N (s :: G)) :
    erase (instantiate s t A) = FirstOrder.instantiate s t (erase A) := eraseSubstitution _ _

theorem eraseWeakenContext {G} (s : Ty) (Gamma : Context N G) :
    (weakenContext s Gamma).map erase = FirstOrder.weakenContext s (Gamma.map erase) := by
  simp only [weakenContext, FirstOrder.weakenContext, List.map_map]
  exact List.map_congr_left (fun A _ => eraseWeaken s A)

theorem embedWeakenContext {G} (s : Ty) (Gamma : FirstOrder.Context G) :
    (FirstOrder.weakenContext s Gamma).map (embed (N := N)) = weakenContext s (Gamma.map embed) := by
  simp only [weakenContext, FirstOrder.weakenContext, List.map_map]
  exact List.map_congr_left (fun A _ => embedSubstitution _ A)

theorem eraseReusable {G} {Gamma : Context N G} (h : Reusable Gamma) :
    FirstOrder.Reusable (Gamma.map erase) := by
  intro A mem
  let .intro B (.intro member same) := List.mem_map.mp mem
  subst A
  let .intro C eq := h B member
  subst B
  exact .intro (erase C) rfl

theorem embedReusable {G} {Gamma : FirstOrder.Context G} (h : FirstOrder.Reusable Gamma) :
    Reusable (Gamma.map (embed (N := N))) := by
  intro A mem
  let .intro B (.intro member same) := List.mem_map.mp mem
  subst A
  let .intro C eq := h B member
  subst B
  exact .intro (embed C) rfl

theorem embedDerivation {G m} {Gamma : FirstOrder.Context G} {C : FirstOrder.Formula G}
    (proof : FirstOrder.Derives m Gamma C) : Derives (N := N) m (Gamma.map embed) (embed C) := by
  induction proof with
  | id => exact .id
  | exchange perm _ ih => exact .exchange (perm.map embed) ih
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | tensorR _ _ ih jh => simpa only [List.map_append, embed] using Derives.tensorR ih jh
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih jh => simpa only [List.map_cons, List.map_append, embed] using Derives.lolliL ih jh
  | withR _ _ ih jh => exact .withR ih jh
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih jh => exact .plusL ih jh
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote reusable _ ih => exact .promote (embedReusable reusable) ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | allR _ ih => exact .allR (by simpa only [embedWeakenContext] using ih)
  | allL _ ih => exact .allL (by simpa only [List.map_cons, FirstOrder.instantiate, FirstOrder.weakenFormula, embedSubstitution, instantiate, weakenFormula] using ih)
  | exR _ ih => exact .exR (by simpa only [FirstOrder.instantiate, FirstOrder.weakenFormula, embedSubstitution, instantiate, weakenFormula] using ih)
  | exL _ ih => exact .exL (by simpa only [List.map_cons, embedWeakenContext, FirstOrder.instantiate, FirstOrder.weakenFormula, embedSubstitution, instantiate, weakenFormula] using ih)
  | cut eq _ _ ih jh => simpa only [List.map_append] using Derives.cut eq ih jh
theorem eraseDerivation {G m} {Gamma : Context N G} {C : Formula N G}
    (proof : Derives m Gamma C) : FirstOrder.Derives m (Gamma.map erase) (erase C) := by
  induction proof with
  | id => exact .id
  | exchange perm _ ih => exact .exchange (perm.map erase) ih
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | tensorR _ _ ih jh => simpa only [List.map_append, erase] using FirstOrder.Derives.tensorR ih jh
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih jh => simpa only [List.map_cons, List.map_append, erase] using FirstOrder.Derives.lolliL ih jh
  | withR _ _ ih jh => exact .withR ih jh
  | withL1 _ ih => exact .withL1 ih
  | withL2 _ ih => exact .withL2 ih
  | plusR1 _ ih => exact .plusR1 ih
  | plusR2 _ ih => exact .plusR2 ih
  | plusL _ _ ih jh => exact .plusL ih jh
  | topR => exact .topR
  | zeroL => exact .zeroL
  | promote reusable _ ih => exact .promote (eraseReusable reusable) ih
  | derelict _ ih => exact .derelict ih
  | weaken _ ih => exact .weaken ih
  | contract _ ih => exact .contract ih
  | allR _ ih => exact .allR (by simpa only [eraseWeakenContext] using ih)
  | allL _ ih => exact .allL (by simpa only [List.map_cons, eraseInstantiate, eraseWeaken] using ih)
  | exR _ ih => exact .exR (by simpa only [eraseInstantiate, eraseWeaken] using ih)
  | exL _ ih => exact .exL (by simpa only [List.map_cons, eraseWeakenContext, eraseInstantiate, eraseWeaken] using ih)
  | cut eq _ _ ih jh => simpa only [List.map_append] using FirstOrder.Derives.cut eq ih jh
  | @nablaR G Gamma s allowed A _ ih =>
    have inst := FirstOrder.substituteDerivation ih (instantiateSubstitution s (defaultTerm s))
    simpa only [eraseWeakenContext, FirstOrder.instantiateWeakenContext, List.map_cons, erase, FirstOrder.instantiate] using inst
  | @nablaL G Gamma s allowed A C _ ih =>
    have inst := FirstOrder.substituteDerivation ih (instantiateSubstitution s (defaultTerm s))
    change FirstOrder.Derives m
      (FirstOrder.instantiate s (defaultTerm s) (erase A) ::
        FirstOrder.substituteContext (instantiateSubstitution s (defaultTerm s))
          ((weakenContext s Gamma).map erase))
      (FirstOrder.substituteFormula (instantiateSubstitution s (defaultTerm s)) (erase (weakenFormula s C))) at inst
    simpa only [eraseWeakenContext, eraseWeaken, FirstOrder.instantiateWeakenContext,
      FirstOrder.instantiateWeakenFormula, List.map_cons, erase] using inst
  | @generic G Gamma s allowed A B _ ih =>
    have inst := FirstOrder.substituteDerivation ih (instantiateSubstitution s (defaultTerm s))
    change FirstOrder.Derives m
      (FirstOrder.instantiate s (defaultTerm s) (erase A) ::
        FirstOrder.substituteContext (instantiateSubstitution s (defaultTerm s))
          ((weakenContext s Gamma).map erase))
      (FirstOrder.instantiate s (defaultTerm s) (erase B)) at inst
    simpa only [eraseWeakenContext, FirstOrder.instantiateWeakenContext, List.map_cons, erase, FirstOrder.instantiate] using inst

/-- Adding generic binders creates no new first-order theorems, in either mode. -/
theorem conservative {G m} (Gamma : FirstOrder.Context G) (C : FirstOrder.Formula G) :
    Derives m (Gamma.map (embed (N := N))) (embed C) <-> FirstOrder.Derives m Gamma C := by
  constructor
  . intro proof
    have old := eraseDerivation proof
    have retract : Function.comp (erase (N := N)) embed = (id : FirstOrder.Formula G -> FirstOrder.Formula G) :=
      funext eraseEmbed
    rw [List.map_map, retract, List.map_id, eraseEmbed] at old
    exact old
  . exact embedDerivation

end Lucifer.Nominal.Linear
