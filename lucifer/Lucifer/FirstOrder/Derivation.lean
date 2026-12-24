import Lucifer.FirstOrder.Term

namespace Lucifer.FirstOrder

abbrev Context (G : List Ty) := List (Formula G)


inductive Mode where
  | full | free

inductive Derives (m : Mode) : {G : List Ty} -> Context G -> Formula G -> Prop where
  | id {G : List Ty} {A : Formula G} : Derives m [A] A
  | exchange {G : List Ty} {Gamma Delta : Context G} {C : Formula G} :
      Gamma.Perm Delta -> Derives m Gamma C -> Derives m Delta C
  | oneR {G : List Ty} : Derives m (G := G) ([] : Context G) Formula.one
  | oneL {G : List Ty} {Gamma : Context G} {C : Formula G} :
      Derives m Gamma C -> Derives m (Formula.one :: Gamma) C
  | tensorR {G : List Ty} {Gamma Delta : Context G} {A B : Formula G} :
      Derives m Gamma A -> Derives m Delta B -> Derives m (Gamma ++ Delta) (Formula.tensor A B)
  | tensorL {G : List Ty} {Gamma : Context G} {A B C : Formula G} :
      Derives m (A :: B :: Gamma) C -> Derives m (Formula.tensor A B :: Gamma) C
  | lolliR {G : List Ty} {Gamma : Context G} {A B : Formula G} :
      Derives m (A :: Gamma) B -> Derives m Gamma (Formula.lolli A B)
  | lolliL {G : List Ty} {Gamma Delta : Context G} {A B C : Formula G} :
      Derives m Gamma A -> Derives m (B :: Delta) C ->
      Derives m (Formula.lolli A B :: Gamma ++ Delta) C
  | withR {G : List Ty} {Gamma : Context G} {A B : Formula G} :
      Derives m Gamma A -> Derives m Gamma B -> Derives m Gamma (Formula.conj A B)
  | withL1 {G : List Ty} {Gamma : Context G} {A B C : Formula G} :
      Derives m (A :: Gamma) C -> Derives m (Formula.conj A B :: Gamma) C
  | withL2 {G : List Ty} {Gamma : Context G} {A B C : Formula G} :
      Derives m (B :: Gamma) C -> Derives m (Formula.conj A B :: Gamma) C
  | plusR1 {G : List Ty} {Gamma : Context G} {A B : Formula G} :
      Derives m Gamma A -> Derives m Gamma (Formula.plus A B)
  | plusR2 {G : List Ty} {Gamma : Context G} {A B : Formula G} :
      Derives m Gamma B -> Derives m Gamma (Formula.plus A B)
  | plusL {G : List Ty} {Gamma : Context G} {A B C : Formula G} :
      Derives m (A :: Gamma) C -> Derives m (B :: Gamma) C ->
      Derives m (Formula.plus A B :: Gamma) C
  | topR {G : List Ty} {Gamma : Context G} : Derives m Gamma Formula.top
  | zeroL {G : List Ty} {Gamma : Context G} {C : Formula G} :
      Derives m (Formula.zero :: Gamma) C
  | promote {G : List Ty} {Gamma : Context G} {A : Formula G} :
      Reusable Gamma -> Derives m Gamma A -> Derives m Gamma (Formula.bang A)
  | derelict {G : List Ty} {Gamma : Context G} {A C : Formula G} :
      Derives m (A :: Gamma) C -> Derives m (Formula.bang A :: Gamma) C
  | weaken {G : List Ty} {Gamma : Context G} {A C : Formula G} :
      Derives m Gamma C -> Derives m (Formula.bang A :: Gamma) C
  | contract {G : List Ty} {Gamma : Context G} {A C : Formula G} :
      Derives m (Formula.bang A :: Formula.bang A :: Gamma) C ->
      Derives m (Formula.bang A :: Gamma) C
  | allR {G : List Ty} {Gamma : Context G} {s : Ty} {A : Formula (s :: G)} :
      Derives m (weakenContext s Gamma) A -> Derives m Gamma (Formula.all s A)
  | allL {G : List Ty} {Gamma : Context G} {s : Ty} {A : Formula (s :: G)}
      {t : Term G s} {C : Formula G} :
      Derives m (instantiate s t A :: Gamma) C -> Derives m (Formula.all s A :: Gamma) C
  | exR {G : List Ty} {Gamma : Context G} {s : Ty} {A : Formula (s :: G)} {t : Term G s} :
      Derives m Gamma (instantiate s t A) -> Derives m Gamma (Formula.ex s A)
  | exL {G : List Ty} {Gamma : Context G} {s : Ty} {A : Formula (s :: G)} {C : Formula G} :
      Derives m (instantiate s (freshTerm s) (weakenFormula s A) ::
        weakenContext s Gamma) (weakenFormula s C) -> Derives m (Formula.ex s A :: Gamma) C
  | cut {G : List Ty} {Gamma Delta : Context G} {A C : Formula G} :
      m = .full -> Derives m Gamma A -> Derives m (A :: Delta) C -> Derives m (Gamma ++ Delta) C

abbrev Provable {G : List Ty} := Derives .full (G := G)
abbrev CutFree {G : List Ty} := Derives .free (G := G)

/-- A proof without cut is accepted in either mode. -/
theorem Derives.ofCutFree {G : List Ty} {D : Context G} {A : Formula G}
    (p : CutFree D A) (m : Mode) : Derives m D A := by
  induction p with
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
  | cut eq => cases eq

def substituteContext {G H : List Ty} (sigma : Substitution G H) (Gamma : Context G) :
    Context H := Gamma.map (substituteFormula sigma)

theorem reusableSubstitute {G H : List Ty} (sigma : Substitution G H)
    {Gamma : Context G} (reusable : Reusable Gamma) :
    Reusable (substituteContext sigma Gamma) := by
  intro A hA
  cases List.mem_map.mp hA with
  | intro B h =>
    cases h with
    | intro hB hEq =>
      subst A
      cases reusable B hB with
      | intro C hBC =>
        subst B
        exact Exists.intro (substituteFormula sigma C) rfl

@[simp] theorem substituteWeakeningCommutes {G H : List Ty} (sigma : Substitution G H)
    (s : Ty) (A : Formula G) :
    substituteFormula (liftSubstitution s sigma) (weakenFormula s A) =
      weakenFormula s (substituteFormula sigma A) := by
  unfold weakenFormula
  calc
    substituteFormula (liftSubstitution s sigma)
        (substituteFormula (weakeningSubstitution s) A) =
        substituteFormula
          (composeSubstitution (weakeningSubstitution s) (liftSubstitution s sigma)) A :=
      substituteFormulaComposition _ _ A
    _ = substituteFormula
        (composeSubstitution sigma (weakeningSubstitution s)) A := by
      congr 1
      funext ty i h
      change substitute (liftSubstitution s sigma) (weaken s (Term.var i h)) =
        substitute (weakeningSubstitution s) (sigma ty i h)
      rw [substituteByWeakening]
      exact substituteWeaken sigma s (Term.var i h)
    _ = substituteFormula (weakeningSubstitution s) (substituteFormula sigma A) :=
      (substituteFormulaComposition _ _ A).symm

@[simp] theorem substituteWeakeningContext {G H : List Ty} (sigma : Substitution G H)
    (s : Ty) (Gamma : Context G) :
    substituteContext (liftSubstitution s sigma) (weakenContext s Gamma) =
      weakenContext s (substituteContext sigma Gamma) := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    change substituteFormula (liftSubstitution s sigma) (weakenFormula s A) ::
        substituteContext (liftSubstitution s sigma) (weakenContext s Gamma) =
      weakenFormula s (substituteFormula sigma A) ::
        weakenContext s (substituteContext sigma Gamma)
    rw [substituteWeakeningCommutes, ih]

theorem substituteFreshExistentialBody {G : List Ty} (s : Ty)
    (term : Term G s) (body : Formula (s :: G)) :
    substituteFormula (instantiateSubstitution s term)
        (instantiate s (freshTerm s) (weakenFormula s body)) = instantiate s term body := by
  rw [substituteInstantiate]
  have hterm : substitute (instantiateSubstitution s term) (freshTerm s) = term := by
    change instantiateSubstitution s term s 0 rfl = term
    exact instantiateSubstitutionZero s term
  rw [hterm, substituteWeakeningCommutes]
  simpa [instantiate] using
    (instantiateWeakenFormula s term (substituteFormula (instantiateSubstitution s term) body))

theorem instantiateWeakenContext {G : List Ty} (s : Ty) (term : Term G s)
    (Gamma : Context G) :
    substituteContext (instantiateSubstitution s term) (weakenContext s Gamma) = Gamma := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    simp only [weakenContext, substituteContext, List.map_cons]
    rw [instantiateWeakenFormula]
    exact congrArg (List.cons A) ih

theorem substituteDerivation {G : List Ty} {m : Mode} {Gamma : Context G}
    {C : Formula G} (derivation : Derives m Gamma C) :
    forall {H : List Ty} (sigma : Substitution G H),
      Derives m (substituteContext sigma Gamma) (substituteFormula sigma C) := by
  induction derivation with
  | id =>
    intro H sigma
    exact .id
  | exchange perm _ ih =>
    intro H sigma
    exact .exchange (perm.map (substituteFormula sigma)) (ih sigma)
  | oneR =>
    intro H sigma
    exact .oneR
  | oneL _ ih =>
    intro H sigma
    simpa [substituteContext, substituteFormula] using Derives.oneL (ih sigma)
  | tensorR _ _ ihA ihB =>
    intro H sigma
    simpa [substituteContext, substituteFormula] using Derives.tensorR (ihA sigma) (ihB sigma)
  | tensorL _ ih =>
    intro H sigma
    simpa [substituteContext, substituteFormula] using Derives.tensorL (ih sigma)
  | lolliR _ ih =>
    intro H sigma
    simpa [substituteContext, substituteFormula] using Derives.lolliR (ih sigma)
  | lolliL _ _ ihA ihB =>
    intro H sigma
    simpa [substituteContext, substituteFormula] using Derives.lolliL (ihA sigma) (ihB sigma)
  | withR _ _ ihA ihB =>
    intro H sigma
    simpa [substituteContext, substituteFormula] using Derives.withR (ihA sigma) (ihB sigma)
  | withL1 _ ih =>
    intro H sigma
    simpa [substituteContext, substituteFormula] using Derives.withL1 (ih sigma)
  | withL2 _ ih =>
    intro H sigma
    simpa [substituteContext, substituteFormula] using Derives.withL2 (ih sigma)
  | plusR1 _ ih =>
    intro H sigma
    simpa [substituteContext, substituteFormula] using Derives.plusR1 (ih sigma)
  | plusR2 _ ih =>
    intro H sigma
    simpa [substituteContext, substituteFormula] using Derives.plusR2 (ih sigma)
  | plusL _ _ ihA ihB =>
    intro H sigma
    simpa [substituteContext, substituteFormula] using Derives.plusL (ihA sigma) (ihB sigma)
  | topR =>
    intro H sigma
    exact .topR
  | zeroL =>
    intro H sigma
    exact .zeroL
  | promote reusable _ ih =>
    intro H sigma
    exact .promote (reusableSubstitute sigma reusable) (ih sigma)
  | derelict _ ih =>
    intro H sigma
    simpa [substituteContext, substituteFormula] using Derives.derelict (ih sigma)
  | weaken _ ih =>
    intro H sigma
    simpa [substituteContext, substituteFormula] using Derives.weaken (ih sigma)
  | contract _ ih =>
    intro H sigma
    simpa [substituteContext, substituteFormula] using Derives.contract (ih sigma)
  | allR _ ih =>
    intro H sigma
    have h := ih (liftSubstitution _ sigma)
    rw [substituteWeakeningContext] at h
    simpa [substituteContext, substituteFormula] using Derives.allR h
  | allL _ ih =>
    intro H sigma
    exact Derives.allL (by
      simpa [substituteContext, substituteFormula, substituteInstantiate] using ih sigma)
  | exR _ ih =>
    intro H sigma
    exact Derives.exR (by
      simpa [substituteContext, substituteFormula, substituteInstantiate] using ih sigma)
  | exL _ ih =>
    intro H sigma
    have h := ih (liftSubstitution _ sigma)
    change Derives m
      (substituteFormula (liftSubstitution _ sigma)
        (instantiate _ (freshTerm _) (weakenFormula _ _)) ::
        substituteContext (liftSubstitution _ sigma) (weakenContext _ _))
      (substituteFormula (liftSubstitution _ sigma) (weakenFormula _ _)) at h
    rw [substituteInstantiate, substituteFreshTerm, substituteWeakeningCommutes,
      substituteWeakeningContext, substituteWeakeningCommutes] at h
    exact Derives.exL h
  | cut hcut _ _ ihA ihB =>
    intro H sigma
    simpa [substituteContext] using Derives.cut hcut (ihA sigma) (ihB sigma)

theorem instantiateExLeftPremise {G : List Ty} {s : Ty} {Gamma : Context G}
    {A : Formula (s :: G)} (term : Term G s) {C : Formula G}
    (premise : Derives .free
      (instantiate s (freshTerm s) (weakenFormula s A) :: weakenContext s Gamma)
      (weakenFormula s C)) :
    Derives .free (instantiate s term A :: Gamma) C := by
  have h := substituteDerivation premise (instantiateSubstitution s term)
  change Derives .free
    (substituteFormula (instantiateSubstitution s term)
        (instantiate s (freshTerm s) (weakenFormula s A)) ::
      substituteContext (instantiateSubstitution s term) (weakenContext s Gamma))
    (substituteFormula (instantiateSubstitution s term) (weakenFormula s C)) at h
  rw [substituteFreshExistentialBody, instantiateWeakenContext, instantiateWeakenFormula] at h
  exact h

def CutsBelow (bound : Nat) : Prop :=
  forall {G : List Ty} {D : Context G} {B C : Formula G} {Gamma : Context G},
    formulaSize B < bound -> Derives .free Gamma B ->
    Derives .free (B :: D) C -> Derives .free (Gamma ++ D) C

theorem allPrincipalReduction {G : List Ty} {D : Context G} {s : Ty} {Gamma : Context G}
    {A : Formula (s :: G)} {C : Formula G} (term : Term G s)
    (producer : Derives .free (weakenContext s Gamma) A)
    (consumer : Derives .free (instantiate s term A :: D) C)
    (smaller : CutsBelow (formulaSize (Formula.all s A))) :
    Derives .free (Gamma ++ D) C := by
  have instantiated := substituteDerivation producer (instantiateSubstitution s term)
  change Derives .free
    (substituteContext (instantiateSubstitution s term) (weakenContext s Gamma))
    (substituteFormula (instantiateSubstitution s term) A) at instantiated
  rw [instantiateWeakenContext] at instantiated
  change Derives .free Gamma (instantiate s term A) at instantiated
  exact smaller (instantiateSmallerThanQuantifier s term A) instantiated consumer

theorem exPrincipalReduction {G : List Ty} {D : Context G} {s : Ty} {Gamma : Context G}
    {A : Formula (s :: G)} {C : Formula G} (term : Term G s)
    (producer : Derives .free Gamma (instantiate s term A))
    (consumer : Derives .free
      (instantiate s (freshTerm s) (weakenFormula s A) :: weakenContext s D)
      (weakenFormula s C))
    (smaller : CutsBelow (formulaSize (Formula.ex s A))) :
    Derives .free (Gamma ++ D) C := by
  exact smaller (instantiateSmallerThanExistential s term A) producer
    (instantiateExLeftPremise term consumer)

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem identitySound {G : List Ty} {A : Formula G} : Valid [A] A := by
  intro M env r h
  rw [interpContextSingleton] at h
  exact h

theorem exchangeSound {G : List Ty} {Gamma Delta : Context G} {C : Formula G}
    (perm : Gamma.Perm Delta) (valid : Valid Gamma C) : Valid Delta C := by
  intro M env r h
  apply valid M env r
  rw [interpContextPerm M env perm]
  exact h

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem oneRightSound {G : List Ty} : Valid ([] : Context G) Formula.one := by
  intro M env r h
  exact h

theorem oneLeftSound {G : List Ty} {Gamma : Context G} {C : Formula G}
    (valid : Valid Gamma C) : Valid (Formula.one :: Gamma) C := by
  intro M env r h
  have hstable : M.resources.Stable (interpContext M Gamma env) := interpContextStable M Gamma env
  change M.resources.pcm.star M.resources.discard (interpContext M Gamma env) r at h
  have hr : interpContext M Gamma env r := by
    have eq := M.resources.discardStar hstable
    rw [eq] at h
    exact h
  exact valid M env r hr

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem allRightSound {G : List Ty} {Gamma : Context G} {s : Ty} {A : Formula (s :: G)}
    (premise : Valid (weakenContext s Gamma) A) :
    Valid Gamma (Formula.all s A) := by
  intro M env r h
  intro value
  have hctx := congrArg (fun P => P r) (weakenContextInterp M Gamma env s value)
  apply premise M (extendEnvironment s value env) r
  rw [hctx]
  exact h

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem allLeftSound {G : List Ty} {Gamma : Context G} {s : Ty} {A : Formula (s :: G)}
    {t : Term G s} {C : Formula G} (premise : Valid (instantiate s t A :: Gamma) C) :
    Valid (Formula.all s A :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (interp M (Formula.all s A) env) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  have body := ha (evaluate t env)
  have instEq := congrArg (fun P => P x) (interpInstantiate M s t A env)
  have inst := instEq.mpr body
  apply premise M env r
  change M.resources.pcm.star (interp M (instantiate s t A) env) (interpContext M Gamma env) r
  exact M.resources.pcm.starIntro join inst hg

theorem exRightSound {G : List Ty} {Gamma : Context G} {s : Ty}
    {A : Formula (s :: G)} {t : Term G s}
    (premise : Valid Gamma (instantiate s t A)) : Valid Gamma (Formula.ex s A) := by
  intro M env r h
  refine Exists.intro (evaluate t env) ?_
  have eq := interpInstantiate M s t A env
  exact (congrArg (fun P => P r) eq).mp (premise M env r h)

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem exLeftSound {G : List Ty} {Gamma : Context G} {s : Ty}
    {A : Formula (s :: G)} {C : Formula G}
    (premise : Valid
      (instantiate s (Term.var (Fin.mk 0 (by simp)) rfl) (weakenFormula s A) ::
        weakenContext s Gamma) (weakenFormula s C)) :
    Valid (Formula.ex s A :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (interp M (Formula.ex s A) env) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hex hgamma
  cases hex with
  | intro value hbody =>
    let envFresh := extendEnvironment s value env
    have weakA := weakenFormulaInterp M A envFresh s value
    have premiseA : interp M
        (instantiate s (Term.var (Fin.mk 0 (by simp)) rfl) (weakenFormula s A)) envFresh x := by
      rw [interpInstantiate]
      change interp M (weakenFormula s A)
        (extendEnvironment s (evaluate (Term.var (Fin.mk 0 (by simp)) rfl) envFresh) envFresh) x
      rw [show evaluate (Term.var (Fin.mk 0 (by simp)) rfl) envFresh = value by rfl]
      rw [weakA]
      exact hbody
    have premiseGamma := congrArg (fun P => P y) (weakenContextInterp M Gamma env s value)
    have premiseC := premise M envFresh r
      (M.resources.pcm.starIntro join premiseA (premiseGamma.mpr hgamma))
    exact (congrArg (fun P => P r) (weakenFormulaInterp M C env s value)).mp premiseC

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem tensorRightSound {G : List Ty} {Gamma Delta : Context G} {A B : Formula G}
    (left : Valid Gamma A) (right : Valid Delta B) :
    Valid (Gamma ++ Delta) (Formula.tensor A B) := by
  intro M env r h
  rw [interpContextAppend] at h
  apply M.resources.pcm.starCases h
  intro x y join hx hy
  exact M.resources.pcm.starIntro join (left M env x hx) (right M env y hy)

theorem cutSound {G : List Ty} {Gamma Delta : Context G} {A C : Formula G}
    (producer : Valid Gamma A) (consumer : Valid (A :: Delta) C) :
    Valid (Gamma ++ Delta) C := by
  intro M env r h
  rw [interpContextAppend] at h
  apply M.resources.pcm.starCases h
  intro x y join hx hy
  have ha := producer M env x hx
  have hconsumer : interpContext M (A :: Delta) env r := by
    change M.resources.pcm.star (interp M A env) (interpContext M Delta env) r
    exact M.resources.pcm.starIntro join ha hy
  exact consumer M env r hconsumer

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem promoteSound {G : List Ty} {Gamma : Context G} {A : Formula G}
    (reusable : Reusable Gamma) (premise : Valid Gamma A) :
    Valid Gamma (Formula.bang A) := by
  intro M env r h
  exact M.resources.bangGreatest (interpContextPersistent M Gamma env reusable)
    (fun x hx => premise M env x hx) r h

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem derelictSound {G : List Ty} {Gamma : Context G} {A C : Formula G}
    (premise : Valid (A :: Gamma) C) : Valid (Formula.bang A :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (M.resources.bang (interp M A env)) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  exact premise M env r (M.resources.pcm.starIntro join (M.resources.derelict ha) hg)

theorem weakenSound {G : List Ty} {Gamma : Context G} {A C : Formula G}
    (premise : Valid Gamma C) : Valid (Formula.bang A :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (M.resources.bang (interp M A env)) (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join ha hg
  have discardX := (M.resources.bangPersistent _).drop ha
  have stable : M.resources.Stable (interpContext M Gamma env) := interpContextStable M Gamma env
  exact premise M env r (stable join discardX hg)

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem withRightSound {G : List Ty} {Gamma : Context G} {A B : Formula G}
    (left : Valid Gamma A) (right : Valid Gamma B) : Valid Gamma (Formula.conj A B) := by
  intro M env r h
  exact And.intro (left M env r h) (right M env r h)

theorem withLeftOneSound {G : List Ty} {Gamma : Context G} {A B C : Formula G}
    (premise : Valid (A :: Gamma) C) : Valid (Formula.conj A B :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (fun q => And (interp M A env q) (interp M B env q))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  exact premise M env r (M.resources.pcm.starIntro join hab.1 hg)

theorem withLeftTwoSound {G : List Ty} {Gamma : Context G} {A B C : Formula G}
    (premise : Valid (B :: Gamma) C) : Valid (Formula.conj A B :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (fun q => And (interp M A env q) (interp M B env q))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  exact premise M env r (M.resources.pcm.starIntro join hab.2 hg)

theorem plusRightOneSound {G : List Ty} {Gamma : Context G} {A B : Formula G}
    (premise : Valid Gamma A) : Valid Gamma (Formula.plus A B) := by
  intro M env r h
  exact Or.inl (premise M env r h)

theorem plusRightTwoSound {G : List Ty} {Gamma : Context G} {A B : Formula G}
    (premise : Valid Gamma B) : Valid Gamma (Formula.plus A B) := by
  intro M env r h
  exact Or.inr (premise M env r h)

theorem plusLeftSound {G : List Ty} {Gamma : Context G} {A B C : Formula G}
    (left : Valid (A :: Gamma) C) (right : Valid (B :: Gamma) C) :
    Valid (Formula.plus A B :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (fun q => Or (interp M A env q) (interp M B env q))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y join hab hg
  cases hab with
  | inl ha => exact left M env r (M.resources.pcm.starIntro join ha hg)
  | inr hb => exact right M env r (M.resources.pcm.starIntro join hb hg)

theorem topRightSound {G : List Ty} {Gamma : Context G} : Valid Gamma Formula.top := by
  intro M env r h
  trivial

theorem zeroLeftSound {G : List Ty} {Gamma : Context G} {C : Formula G} :
    Valid (Formula.zero :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (fun _ => False) (interpContext M Gamma env) r at h
  exact M.resources.pcm.starCases h (fun _ _ _ hz _ => hz.elim)

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem tensorLeftSound {G : List Ty} {Gamma : Context G} {A B C : Formula G}
    (premise : Valid (A :: B :: Gamma) C) :
    Valid (Formula.tensor A B :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (M.resources.pcm.star (interp M A env) (interp M B env))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro ab rest joinOuter hab hrest
  apply M.resources.pcm.starCases hab
  intro a b joinInner ha hb
  cases M.resources.pcm.reassoc joinInner joinOuter with
  | intro brest hjoins =>
    cases hjoins with
    | intro joinBR joinA =>
      apply premise M env r
      change M.resources.pcm.star (interp M A env)
        (M.resources.pcm.star (interp M B env) (interpContext M Gamma env)) r
      exact M.resources.pcm.starIntro joinA ha (M.resources.pcm.starIntro joinBR hb hrest)

theorem lolliRightSound {G : List Ty} {Gamma : Context G} {A B : Formula G}
    (premise : Valid (A :: Gamma) B) : Valid Gamma (Formula.lolli A B) := by
  intro M env r h x result join hx
  have combined := M.resources.pcm.starIntro join hx h
  have body := premise M env result combined
  exact body

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem lolliLeftSound {G : List Ty} {Gamma Delta : Context G} {A B C : Formula G}
    (produce : Valid Gamma A) (consume : Valid (B :: Delta) C) :
    Valid (Formula.lolli A B :: Gamma ++ Delta) C := by
  intro M env r h
  rw [interpContextAppend] at h
  simp only [interpContext] at h
  change M.resources.pcm.star
    (M.resources.pcm.star (M.resources.pcm.wand (interp M A env) (interp M B env))
      (interpContext M Gamma env)) (interpContext M Delta env) r at h
  apply M.resources.pcm.starCases h
  intro fgdelta d joinOuter hfgdelta hdelta
  apply M.resources.pcm.starCases hfgdelta
  intro f g joinFG hfun hgamma
  have ha := produce M env g hgamma
  have hb := hfun g fgdelta (M.resources.pcm.comm joinFG) ha
  have hconsume : interpContext M (B :: Delta) env r := by
    change M.resources.pcm.star (interp M B env) (interpContext M Delta env) r
    exact M.resources.pcm.starIntro joinOuter hb hdelta
  exact consume M env r hconsume

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem contractSound {G : List Ty} {Gamma : Context G} {A C : Formula G}
    (premise : Valid (Formula.bang A :: Formula.bang A :: Gamma) C) :
    Valid (Formula.bang A :: Gamma) C := by
  intro M env r h
  change M.resources.pcm.star (M.resources.bang (interp M A env))
    (interpContext M Gamma env) r at h
  apply M.resources.pcm.starCases h
  intro x y joinOuter hBang hGamma
  apply M.resources.pcm.starCases ((M.resources.bangPersistent _).copy hBang)
  intro x1 x2 joinCopy h1 h2
  cases M.resources.pcm.reassoc joinCopy joinOuter with
  | intro x2y hjoins =>
    cases hjoins with
    | intro join2y join1 =>
      apply premise M env r
      change M.resources.pcm.star (M.resources.bang (interp M A env))
        (M.resources.pcm.star (M.resources.bang (interp M A env)) (interpContext M Gamma env)) r
      exact M.resources.pcm.starIntro join1 h1 (M.resources.pcm.starIntro join2y h2 hGamma)

end Lucifer.FirstOrder

namespace Lucifer.FirstOrder

theorem soundness {m : Mode} {G : List Ty} {Gamma : Context G} {C : Formula G}
    (d : Derives m Gamma C) : Valid Gamma C := by
  induction d with
  | id => exact identitySound
  | exchange perm _ ih => exact exchangeSound perm ih
  | oneR => exact oneRightSound
  | oneL _ ih => exact oneLeftSound ih
  | tensorR _ _ ih1 ih2 => exact tensorRightSound ih1 ih2
  | tensorL _ ih => exact tensorLeftSound ih
  | lolliR _ ih => exact lolliRightSound ih
  | lolliL _ _ ih1 ih2 => exact lolliLeftSound ih1 ih2
  | withR _ _ ih1 ih2 => exact withRightSound ih1 ih2
  | withL1 _ ih => exact withLeftOneSound ih
  | withL2 _ ih => exact withLeftTwoSound ih
  | plusR1 _ ih => exact plusRightOneSound ih
  | plusR2 _ ih => exact plusRightTwoSound ih
  | plusL _ _ ih1 ih2 => exact plusLeftSound ih1 ih2
  | topR => exact topRightSound
  | zeroL => exact zeroLeftSound
  | promote reusable _ ih => exact promoteSound reusable ih
  | derelict _ ih => exact derelictSound ih
  | weaken _ ih => exact weakenSound ih
  | contract _ ih => exact contractSound ih
  | allR _ ih => exact allRightSound ih
  | allL _ ih => exact allLeftSound ih
  | exR _ ih => exact exRightSound ih
  | exL _ ih => exact exLeftSound ih
  | cut _ _ _ ih1 ih2 => exact cutSound ih1 ih2

end Lucifer.FirstOrder
