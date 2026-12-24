import Lucifer.Nominal.Linear.Syntax
import Lucifer.FirstOrder.Derivation

namespace Lucifer.Nominal.Linear
open FirstOrder
variable {N : List Ty}





inductive Derives (m : Mode) : {G : List Ty} -> Context N G -> Formula N G -> Prop where
  | id {G : List Ty} {A : Formula N G} : Derives m [A] A
  | exchange {G : List Ty} {Gamma Delta : Context N G} {C : Formula N G} :
      Gamma.Perm Delta -> Derives m Gamma C -> Derives m Delta C
  | oneR {G : List Ty} : Derives m (G := G) ([] : Context N G) Formula.one
  | oneL {G : List Ty} {Gamma : Context N G} {C : Formula N G} :
      Derives m Gamma C -> Derives m (Formula.one :: Gamma) C
  | tensorR {G : List Ty} {Gamma Delta : Context N G} {A B : Formula N G} :
      Derives m Gamma A -> Derives m Delta B -> Derives m (Gamma ++ Delta) (Formula.tensor A B)
  | tensorL {G : List Ty} {Gamma : Context N G} {A B C : Formula N G} :
      Derives m (A :: B :: Gamma) C -> Derives m (Formula.tensor A B :: Gamma) C
  | lolliR {G : List Ty} {Gamma : Context N G} {A B : Formula N G} :
      Derives m (A :: Gamma) B -> Derives m Gamma (Formula.lolli A B)
  | lolliL {G : List Ty} {Gamma Delta : Context N G} {A B C : Formula N G} :
      Derives m Gamma A -> Derives m (B :: Delta) C ->
      Derives m (Formula.lolli A B :: Gamma ++ Delta) C
  | withR {G : List Ty} {Gamma : Context N G} {A B : Formula N G} :
      Derives m Gamma A -> Derives m Gamma B -> Derives m Gamma (Formula.conj A B)
  | withL1 {G : List Ty} {Gamma : Context N G} {A B C : Formula N G} :
      Derives m (A :: Gamma) C -> Derives m (Formula.conj A B :: Gamma) C
  | withL2 {G : List Ty} {Gamma : Context N G} {A B C : Formula N G} :
      Derives m (B :: Gamma) C -> Derives m (Formula.conj A B :: Gamma) C
  | plusR1 {G : List Ty} {Gamma : Context N G} {A B : Formula N G} :
      Derives m Gamma A -> Derives m Gamma (Formula.plus A B)
  | plusR2 {G : List Ty} {Gamma : Context N G} {A B : Formula N G} :
      Derives m Gamma B -> Derives m Gamma (Formula.plus A B)
  | plusL {G : List Ty} {Gamma : Context N G} {A B C : Formula N G} :
      Derives m (A :: Gamma) C -> Derives m (B :: Gamma) C ->
      Derives m (Formula.plus A B :: Gamma) C
  | topR {G : List Ty} {Gamma : Context N G} : Derives m Gamma Formula.top
  | zeroL {G : List Ty} {Gamma : Context N G} {C : Formula N G} :
      Derives m (Formula.zero :: Gamma) C
  | promote {G : List Ty} {Gamma : Context N G} {A : Formula N G} :
      Reusable Gamma -> Derives m Gamma A -> Derives m Gamma (Formula.bang A)
  | derelict {G : List Ty} {Gamma : Context N G} {A C : Formula N G} :
      Derives m (A :: Gamma) C -> Derives m (Formula.bang A :: Gamma) C
  | weaken {G : List Ty} {Gamma : Context N G} {A C : Formula N G} :
      Derives m Gamma C -> Derives m (Formula.bang A :: Gamma) C
  | contract {G : List Ty} {Gamma : Context N G} {A C : Formula N G} :
      Derives m (Formula.bang A :: Formula.bang A :: Gamma) C ->
      Derives m (Formula.bang A :: Gamma) C
  | allR {G : List Ty} {Gamma : Context N G} {s : Ty} {A : Formula N (s :: G)} :
      Derives m (weakenContext s Gamma) A -> Derives m Gamma (Formula.all s A)
  | allL {G : List Ty} {Gamma : Context N G} {s : Ty} {A : Formula N (s :: G)}
      {t : Term G s} {C : Formula N G} :
      Derives m (instantiate s t A :: Gamma) C -> Derives m (Formula.all s A :: Gamma) C
  | exR {G : List Ty} {Gamma : Context N G} {s : Ty} {A : Formula N (s :: G)} {t : Term G s} :
      Derives m Gamma (instantiate s t A) -> Derives m Gamma (Formula.ex s A)
  | exL {G : List Ty} {Gamma : Context N G} {s : Ty} {A : Formula N (s :: G)} {C : Formula N G} :
      Derives m (instantiate s (freshTerm s) (weakenFormula s A) ::
        weakenContext s Gamma) (weakenFormula s C) -> Derives m (Formula.ex s A :: Gamma) C
  | nablaR {G : List Ty} {Gamma : Context N G} {s : Ty} {allowed : List.Mem s N}
      {A : Formula N (s :: G)} :
      Derives m (weakenContext s Gamma) A -> Derives m Gamma (Formula.nabla s allowed A)
  | nablaL {G : List Ty} {Gamma : Context N G} {s : Ty} {allowed : List.Mem s N}
      {A : Formula N (s :: G)} {C : Formula N G} :
      Derives m (A :: weakenContext s Gamma) (weakenFormula s C) ->
      Derives m (Formula.nabla s allowed A :: Gamma) C
  | generic {G : List Ty} {Gamma : Context N G} {s : Ty} {allowed : List.Mem s N}
      {A B : Formula N (s :: G)} :
      Derives m (A :: weakenContext s Gamma) B ->
      Derives m (Formula.nabla s allowed A :: Gamma) (Formula.nabla s allowed B)
  | cut {G : List Ty} {Gamma Delta : Context N G} {A C : Formula N G} :
      m = .full -> Derives m Gamma A -> Derives m (A :: Delta) C -> Derives m (Gamma ++ Delta) C

abbrev Provable {G : List Ty} := Derives (N := N) .full (G := G)
abbrev CutFree {G : List Ty} := Derives (N := N) .free (G := G)

/-- A proof without cut is accepted in either mode. -/
theorem Derives.ofCutFree {G : List Ty} {D : Context N G} {A : Formula N G}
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
  | nablaR _ ih => exact .nablaR ih
  | nablaL _ ih => exact .nablaL ih
  | generic _ ih => exact .generic ih
  | cut eq => cases eq

def substituteContext {G H : List Ty} (sigma : Substitution G H) (Gamma : Context N G) :
    Context N H := Gamma.map (substituteFormula sigma)

theorem reusableSubstitute {G H : List Ty} (sigma : Substitution G H)
    {Gamma : Context N G} (reusable : Reusable Gamma) :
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
    (s : Ty) (A : Formula N G) :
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
    (s : Ty) (Gamma : Context N G) :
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
    (term : Term G s) (body : Formula N (s :: G)) :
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
    (Gamma : Context N G) :
    substituteContext (instantiateSubstitution s term) (weakenContext s Gamma) = Gamma := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    simp only [weakenContext, substituteContext, List.map_cons]
    rw [instantiateWeakenFormula]
    exact congrArg (List.cons A) ih

theorem substituteDerivation {G : List Ty} {m : Mode} {Gamma : Context N G}
    {C : Formula N G} (derivation : Derives m Gamma C) :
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
  | nablaR _ ih =>
    intro H sigma
    exact .nablaR (by simpa only [substituteWeakeningContext] using ih (liftSubstitution _ sigma))
  | nablaL _ ih =>
    intro H sigma
    have h := ih (liftSubstitution _ sigma)
    change Derives m (substituteFormula (liftSubstitution _ sigma) _ ::
      substituteContext (liftSubstitution _ sigma) (weakenContext _ _))
      (substituteFormula (liftSubstitution _ sigma) (weakenFormula _ _)) at h
    rw [substituteWeakeningContext, substituteWeakeningCommutes] at h
    exact .nablaL h
  | generic _ ih =>
    intro H sigma
    have h := ih (liftSubstitution _ sigma)
    change Derives m (substituteFormula (liftSubstitution _ sigma) _ ::
      substituteContext (liftSubstitution _ sigma) (weakenContext _ _)) _ at h
    rw [substituteWeakeningContext] at h
    exact .generic h
  | cut hcut _ _ ihA ihB =>
    intro H sigma
    simpa [substituteContext] using Derives.cut hcut (ihA sigma) (ihB sigma)

theorem instantiateExLeftPremise {G : List Ty} {s : Ty} {Gamma : Context N G}
    {A : Formula N (s :: G)} (term : Term G s) {C : Formula N G}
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

def CutsBelow (N : List Ty) (bound : Nat) : Prop :=
  forall {G : List Ty} {D : Context N G} {B C : Formula N G} {Gamma : Context N G},
    formulaSize B < bound -> Derives .free Gamma B ->
    Derives .free (B :: D) C -> Derives .free (Gamma ++ D) C

theorem allPrincipalReduction {G : List Ty} {D : Context N G} {s : Ty} {Gamma : Context N G}
    {A : Formula N (s :: G)} {C : Formula N G} (term : Term G s)
    (producer : Derives .free (weakenContext s Gamma) A)
    (consumer : Derives .free (instantiate s term A :: D) C)
    (smaller : CutsBelow N (formulaSize (Formula.all s A))) :
    Derives .free (Gamma ++ D) C := by
  have instantiated := substituteDerivation producer (instantiateSubstitution s term)
  change Derives .free
    (substituteContext (instantiateSubstitution s term) (weakenContext s Gamma))
    (substituteFormula (instantiateSubstitution s term) A) at instantiated
  rw [instantiateWeakenContext] at instantiated
  change Derives .free Gamma (instantiate s term A) at instantiated
  exact smaller (instantiateSmallerThanQuantifier s term A) instantiated consumer

theorem exPrincipalReduction {G : List Ty} {D : Context N G} {s : Ty} {Gamma : Context N G}
    {A : Formula N (s :: G)} {C : Formula N G} (term : Term G s)
    (producer : Derives .free Gamma (instantiate s term A))
    (consumer : Derives .free
      (instantiate s (freshTerm s) (weakenFormula s A) :: weakenContext s D)
      (weakenFormula s C))
    (smaller : CutsBelow N (formulaSize (Formula.ex s A))) :
    Derives .free (Gamma ++ D) C := by
  exact smaller (instantiateSmallerThanExistential s term A) producer
    (instantiateExLeftPremise term consumer)

/-- Remove an unused variable after a principal generic cut. This uses a
    nullary first-order symbol, and is valid for this fragment without
    history-dependent equality or freshness assumptions. -/
theorem restrictScope {G : List Ty} (s : Ty) {Gamma : Context N G} {C : Formula N G}
    {m : Mode} (proof : Derives m (weakenContext s Gamma) (weakenFormula s C)) :
    Derives m Gamma C := by
  let symbol : FunctionSymbol := {arity := 0, domain := Fin.elim0, result := s}
  let term : Term G s := .apply symbol (fun i => nomatch i)
  have back := substituteDerivation proof (instantiateSubstitution s term)
  simpa only [instantiateWeakenContext, instantiateWeakenFormula] using back

end Lucifer.Nominal.Linear
