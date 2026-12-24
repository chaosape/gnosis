import Lucifer.Nominal.Linear.Derivation
import Lucifer.FirstOrder.Derivation

namespace Lucifer.Nominal.Synchronized
open FirstOrder
variable {N : List Ty}





inductive Derives (m : Mode) : {G : List Ty} -> Linear.Context N G -> Linear.Formula N G -> Prop where
  | id {G : List Ty} {A : Linear.Formula N G} : Derives m [A] A
  | exchange {G : List Ty} {Gamma Delta : Linear.Context N G} {C : Linear.Formula N G} :
      Gamma.Perm Delta -> Derives m Gamma C -> Derives m Delta C
  | oneR {G : List Ty} : Derives m (G := G) ([] : Linear.Context N G) Linear.Formula.one
  | oneL {G : List Ty} {Gamma : Linear.Context N G} {C : Linear.Formula N G} :
      Derives m Gamma C -> Derives m (Linear.Formula.one :: Gamma) C
  | tensorR {G : List Ty} {Gamma Delta : Linear.Context N G} {A B : Linear.Formula N G} :
      Derives m Gamma A -> Derives m Delta B -> Derives m (Gamma ++ Delta) (Linear.Formula.tensor A B)
  | tensorL {G : List Ty} {Gamma : Linear.Context N G} {A B C : Linear.Formula N G} :
      Derives m (A :: B :: Gamma) C -> Derives m (Linear.Formula.tensor A B :: Gamma) C
  | lolliR {G : List Ty} {Gamma : Linear.Context N G} {A B : Linear.Formula N G} :
      Derives m (A :: Gamma) B -> Derives m Gamma (Linear.Formula.lolli A B)
  | lolliL {G : List Ty} {Gamma Delta : Linear.Context N G} {A B C : Linear.Formula N G} :
      Derives m Gamma A -> Derives m (B :: Delta) C ->
      Derives m (Linear.Formula.lolli A B :: Gamma ++ Delta) C
  | withR {G : List Ty} {Gamma : Linear.Context N G} {A B : Linear.Formula N G} :
      Derives m Gamma A -> Derives m Gamma B -> Derives m Gamma (Linear.Formula.conj A B)
  | withL1 {G : List Ty} {Gamma : Linear.Context N G} {A B C : Linear.Formula N G} :
      Derives m (A :: Gamma) C -> Derives m (Linear.Formula.conj A B :: Gamma) C
  | withL2 {G : List Ty} {Gamma : Linear.Context N G} {A B C : Linear.Formula N G} :
      Derives m (B :: Gamma) C -> Derives m (Linear.Formula.conj A B :: Gamma) C
  | plusR1 {G : List Ty} {Gamma : Linear.Context N G} {A B : Linear.Formula N G} :
      Derives m Gamma A -> Derives m Gamma (Linear.Formula.plus A B)
  | plusR2 {G : List Ty} {Gamma : Linear.Context N G} {A B : Linear.Formula N G} :
      Derives m Gamma B -> Derives m Gamma (Linear.Formula.plus A B)
  | plusL {G : List Ty} {Gamma : Linear.Context N G} {A B C : Linear.Formula N G} :
      Derives m (A :: Gamma) C -> Derives m (B :: Gamma) C ->
      Derives m (Linear.Formula.plus A B :: Gamma) C
  | topR {G : List Ty} {Gamma : Linear.Context N G} : Derives m Gamma Linear.Formula.top
  | zeroL {G : List Ty} {Gamma : Linear.Context N G} {C : Linear.Formula N G} :
      Derives m (Linear.Formula.zero :: Gamma) C
  | promote {G : List Ty} {Gamma : Linear.Context N G} {A : Linear.Formula N G} :
      Linear.Reusable Gamma -> Derives m Gamma A -> Derives m Gamma (Linear.Formula.bang A)
  | derelict {G : List Ty} {Gamma : Linear.Context N G} {A C : Linear.Formula N G} :
      Derives m (A :: Gamma) C -> Derives m (Linear.Formula.bang A :: Gamma) C
  | weaken {G : List Ty} {Gamma : Linear.Context N G} {A C : Linear.Formula N G} :
      Derives m Gamma C -> Derives m (Linear.Formula.bang A :: Gamma) C
  | contract {G : List Ty} {Gamma : Linear.Context N G} {A C : Linear.Formula N G} :
      Derives m (Linear.Formula.bang A :: Linear.Formula.bang A :: Gamma) C ->
      Derives m (Linear.Formula.bang A :: Gamma) C
  | allR {G : List Ty} {Gamma : Linear.Context N G} {s : Ty} {A : Linear.Formula N (s :: G)} :
      Derives m (Linear.weakenContext s Gamma) A -> Derives m Gamma (Linear.Formula.all s A)
  | allL {G : List Ty} {Gamma : Linear.Context N G} {s : Ty} {A : Linear.Formula N (s :: G)}
      {t : Term G s} {C : Linear.Formula N G} :
      Derives m (Linear.instantiate s t A :: Gamma) C -> Derives m (Linear.Formula.all s A :: Gamma) C
  | exR {G : List Ty} {Gamma : Linear.Context N G} {s : Ty} {A : Linear.Formula N (s :: G)} {t : Term G s} :
      Derives m Gamma (Linear.instantiate s t A) -> Derives m Gamma (Linear.Formula.ex s A)
  | exL {G : List Ty} {Gamma : Linear.Context N G} {s : Ty} {A : Linear.Formula N (s :: G)} {C : Linear.Formula N G} :
      Derives m (Linear.instantiate s (freshTerm s) (Linear.weakenFormula s A) ::
        Linear.weakenContext s Gamma) (Linear.weakenFormula s C) -> Derives m (Linear.Formula.ex s A :: Gamma) C
  | nablaR {G : List Ty} {Gamma : Linear.Context N G} {s : Ty} {allowed : List.Mem s N}
      {A : Linear.Formula N (s :: G)} :
      Derives m (Linear.weakenContext s Gamma) A -> Derives m Gamma (Linear.Formula.nabla s allowed A)
  | nablaL {G : List Ty} {Gamma : Linear.Context N G} {s : Ty} {allowed : List.Mem s N}
      {A : Linear.Formula N (s :: G)} {C : Linear.Formula N G} :
      Derives m (A :: Linear.weakenContext s Gamma) (Linear.weakenFormula s C) ->
      Derives m (Linear.Formula.nabla s allowed A :: Gamma) C
  | generic {G : List Ty} {Gamma : Linear.Context N G} {s : Ty} {allowed : List.Mem s N}
      {A B : Linear.Formula N (s :: G)} :
      Derives m (A :: Linear.weakenContext s Gamma) B ->
      Derives m (Linear.Formula.nabla s allowed A :: Gamma) (Linear.Formula.nabla s allowed B)
  | blockR {G : List Ty} {Gamma : Linear.Context N G} {s : Ty} {allowed : List.Mem s N}
      {bodies : Linear.Context N (s :: G)} {B : Linear.Formula N (s :: G)} :
      Derives m (bodies ++ Linear.weakenContext s Gamma) B ->
      Derives m (bodies.map (Linear.Formula.nabla s allowed) ++ Gamma) (.nabla s allowed B)
  | blockL {G : List Ty} {Gamma : Linear.Context N G} {s : Ty} {allowed : List.Mem s N}
      {bodies : Linear.Context N (s :: G)} {C : Linear.Formula N G} :
      Derives m (bodies ++ Linear.weakenContext s Gamma) (Linear.weakenFormula s C) ->
      Derives m (bodies.map (Linear.Formula.nabla s allowed) ++ Gamma) C
  | cut {G : List Ty} {Gamma Delta : Linear.Context N G} {A C : Linear.Formula N G} :
      m = .full -> Derives m Gamma A -> Derives m (A :: Delta) C -> Derives m (Gamma ++ Delta) C

abbrev Provable {G : List Ty} := Derives (N := N) .full (G := G)
abbrev CutFree {G : List Ty} := Derives (N := N) .free (G := G)

/-- A proof without cut is accepted in either mode. -/
theorem Derives.ofCutFree {G : List Ty} {D : Linear.Context N G} {A : Linear.Formula N G}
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
  | blockR _ ih => exact .blockR ih
  | blockL _ ih => exact .blockL ih
  | cut eq => cases eq

def substituteContext {G H : List Ty} (sigma : Substitution G H) (Gamma : Linear.Context N G) :
    Linear.Context N H := Gamma.map (Linear.substituteFormula sigma)

theorem reusableSubstitute {G H : List Ty} (sigma : Substitution G H)
    {Gamma : Linear.Context N G} (reusable : Linear.Reusable Gamma) :
    Linear.Reusable (substituteContext sigma Gamma) := by
  intro A hA
  cases List.mem_map.mp hA with
  | intro B h =>
    cases h with
    | intro hB hEq =>
      subst A
      cases reusable B hB with
      | intro C hBC =>
        subst B
        exact Exists.intro (Linear.substituteFormula sigma C) rfl

@[simp] theorem substituteWeakeningCommutes {G H : List Ty} (sigma : Substitution G H)
    (s : Ty) (A : Linear.Formula N G) :
    Linear.substituteFormula (liftSubstitution s sigma) (Linear.weakenFormula s A) =
      Linear.weakenFormula s (Linear.substituteFormula sigma A) := by
  unfold Linear.weakenFormula
  calc
    Linear.substituteFormula (liftSubstitution s sigma)
        (Linear.substituteFormula (weakeningSubstitution s) A) =
        Linear.substituteFormula
          (composeSubstitution (weakeningSubstitution s) (liftSubstitution s sigma)) A :=
      Linear.substituteFormulaComposition _ _ A
    _ = Linear.substituteFormula
        (composeSubstitution sigma (weakeningSubstitution s)) A := by
      congr 1
      funext ty i h
      change substitute (liftSubstitution s sigma) (weaken s (Term.var i h)) =
        substitute (weakeningSubstitution s) (sigma ty i h)
      rw [substituteByWeakening]
      exact substituteWeaken sigma s (Term.var i h)
    _ = Linear.substituteFormula (weakeningSubstitution s) (Linear.substituteFormula sigma A) :=
      (Linear.substituteFormulaComposition _ _ A).symm

@[simp] theorem substituteWeakeningContext {G H : List Ty} (sigma : Substitution G H)
    (s : Ty) (Gamma : Linear.Context N G) :
    substituteContext (liftSubstitution s sigma) (Linear.weakenContext s Gamma) =
      Linear.weakenContext s (substituteContext sigma Gamma) := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    change Linear.substituteFormula (liftSubstitution s sigma) (Linear.weakenFormula s A) ::
        substituteContext (liftSubstitution s sigma) (Linear.weakenContext s Gamma) =
      Linear.weakenFormula s (Linear.substituteFormula sigma A) ::
        Linear.weakenContext s (substituteContext sigma Gamma)
    rw [substituteWeakeningCommutes, ih]

theorem substituteFreshExistentialBody {G : List Ty} (s : Ty)
    (term : Term G s) (body : Linear.Formula N (s :: G)) :
    Linear.substituteFormula (instantiateSubstitution s term)
        (Linear.instantiate s (freshTerm s) (Linear.weakenFormula s body)) = Linear.instantiate s term body := by
  rw [Linear.substituteInstantiate]
  have hterm : substitute (instantiateSubstitution s term) (freshTerm s) = term := by
    change instantiateSubstitution s term s 0 rfl = term
    exact instantiateSubstitutionZero s term
  rw [hterm, substituteWeakeningCommutes]
  simpa [Linear.instantiate] using
    (Linear.instantiateWeakenFormula s term (Linear.substituteFormula (instantiateSubstitution s term) body))

theorem instantiateWeakenContext {G : List Ty} (s : Ty) (term : Term G s)
    (Gamma : Linear.Context N G) :
    substituteContext (instantiateSubstitution s term) (Linear.weakenContext s Gamma) = Gamma := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    simp only [Linear.weakenContext, substituteContext, List.map_cons]
    rw [Linear.instantiateWeakenFormula]
    exact congrArg (List.cons A) ih

theorem substituteNablaContext {G H : List Ty} (s : Ty) (allowed : List.Mem s N)
    (sigma : Substitution G H) (bodies : Linear.Context N (s :: G)) :
    substituteContext sigma (bodies.map (Linear.Formula.nabla s allowed)) =
      (substituteContext (liftSubstitution s sigma) bodies).map (Linear.Formula.nabla s allowed) := by
  simp only [substituteContext, List.map_map, Function.comp_def, Linear.substituteFormula]

theorem substituteDerivation {G : List Ty} {m : Mode} {Gamma : Linear.Context N G}
    {C : Linear.Formula N G} (derivation : Derives m Gamma C) :
    forall {H : List Ty} (sigma : Substitution G H),
      Derives m (substituteContext sigma Gamma) (Linear.substituteFormula sigma C) := by
  induction derivation with
  | id =>
    intro H sigma
    exact .id
  | exchange perm _ ih =>
    intro H sigma
    exact .exchange (perm.map (Linear.substituteFormula sigma)) (ih sigma)
  | oneR =>
    intro H sigma
    exact .oneR
  | oneL _ ih =>
    intro H sigma
    simpa [substituteContext, Linear.substituteFormula] using Derives.oneL (ih sigma)
  | tensorR _ _ ihA ihB =>
    intro H sigma
    simpa [substituteContext, Linear.substituteFormula] using Derives.tensorR (ihA sigma) (ihB sigma)
  | tensorL _ ih =>
    intro H sigma
    simpa [substituteContext, Linear.substituteFormula] using Derives.tensorL (ih sigma)
  | lolliR _ ih =>
    intro H sigma
    simpa [substituteContext, Linear.substituteFormula] using Derives.lolliR (ih sigma)
  | lolliL _ _ ihA ihB =>
    intro H sigma
    simpa [substituteContext, Linear.substituteFormula] using Derives.lolliL (ihA sigma) (ihB sigma)
  | withR _ _ ihA ihB =>
    intro H sigma
    simpa [substituteContext, Linear.substituteFormula] using Derives.withR (ihA sigma) (ihB sigma)
  | withL1 _ ih =>
    intro H sigma
    simpa [substituteContext, Linear.substituteFormula] using Derives.withL1 (ih sigma)
  | withL2 _ ih =>
    intro H sigma
    simpa [substituteContext, Linear.substituteFormula] using Derives.withL2 (ih sigma)
  | plusR1 _ ih =>
    intro H sigma
    simpa [substituteContext, Linear.substituteFormula] using Derives.plusR1 (ih sigma)
  | plusR2 _ ih =>
    intro H sigma
    simpa [substituteContext, Linear.substituteFormula] using Derives.plusR2 (ih sigma)
  | plusL _ _ ihA ihB =>
    intro H sigma
    simpa [substituteContext, Linear.substituteFormula] using Derives.plusL (ihA sigma) (ihB sigma)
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
    simpa [substituteContext, Linear.substituteFormula] using Derives.derelict (ih sigma)
  | weaken _ ih =>
    intro H sigma
    simpa [substituteContext, Linear.substituteFormula] using Derives.weaken (ih sigma)
  | contract _ ih =>
    intro H sigma
    simpa [substituteContext, Linear.substituteFormula] using Derives.contract (ih sigma)
  | allR _ ih =>
    intro H sigma
    have h := ih (liftSubstitution _ sigma)
    rw [substituteWeakeningContext] at h
    simpa [substituteContext, Linear.substituteFormula] using Derives.allR h
  | allL _ ih =>
    intro H sigma
    exact Derives.allL (by
      simpa [substituteContext, Linear.substituteFormula, Linear.substituteInstantiate] using ih sigma)
  | exR _ ih =>
    intro H sigma
    exact Derives.exR (by
      simpa [substituteContext, Linear.substituteFormula, Linear.substituteInstantiate] using ih sigma)
  | exL _ ih =>
    intro H sigma
    have h := ih (liftSubstitution _ sigma)
    change Derives m
      (Linear.substituteFormula (liftSubstitution _ sigma)
        (Linear.instantiate _ (freshTerm _) (Linear.weakenFormula _ _)) ::
        substituteContext (liftSubstitution _ sigma) (Linear.weakenContext _ _))
      (Linear.substituteFormula (liftSubstitution _ sigma) (Linear.weakenFormula _ _)) at h
    rw [Linear.substituteInstantiate, substituteFreshTerm, substituteWeakeningCommutes,
      substituteWeakeningContext, substituteWeakeningCommutes] at h
    exact Derives.exL h
  | nablaR _ ih =>
    intro H sigma
    exact .nablaR (by simpa only [substituteWeakeningContext] using ih (liftSubstitution _ sigma))
  | nablaL _ ih =>
    intro H sigma
    have h := ih (liftSubstitution _ sigma)
    change Derives m (Linear.substituteFormula (liftSubstitution _ sigma) _ ::
      substituteContext (liftSubstitution _ sigma) (Linear.weakenContext _ _))
      (Linear.substituteFormula (liftSubstitution _ sigma) (Linear.weakenFormula _ _)) at h
    rw [substituteWeakeningContext, substituteWeakeningCommutes] at h
    exact .nablaL h
  | generic _ ih =>
    intro H sigma
    have h := ih (liftSubstitution _ sigma)
    change Derives m (Linear.substituteFormula (liftSubstitution _ sigma) _ ::
      substituteContext (liftSubstitution _ sigma) (Linear.weakenContext _ _)) _ at h
    rw [substituteWeakeningContext] at h
    exact .generic h
  | @blockR G Gamma s allowed bodies B _ ih =>
    intro H sigma
    have h := ih (liftSubstitution s sigma)
    change Derives m (substituteContext (liftSubstitution s sigma) (bodies ++ Linear.weakenContext s Gamma)) _ at h
    simp only [substituteContext, List.map_append] at h
    change Derives m (substituteContext (liftSubstitution s sigma) bodies ++
      substituteContext (liftSubstitution s sigma) (Linear.weakenContext s Gamma)) _ at h
    rw [substituteWeakeningContext] at h
    simpa only [substituteContext, List.map_append, List.map_map, Function.comp_def, Linear.substituteFormula] using
      (Derives.blockR (allowed := allowed) h)
  | @blockL G Gamma s allowed bodies C _ ih =>
    intro H sigma
    have h := ih (liftSubstitution s sigma)
    change Derives m (substituteContext (liftSubstitution s sigma) (bodies ++ Linear.weakenContext s Gamma))
      (Linear.substituteFormula (liftSubstitution s sigma) (Linear.weakenFormula s C)) at h
    simp only [substituteContext, List.map_append] at h
    change Derives m (substituteContext (liftSubstitution s sigma) bodies ++
      substituteContext (liftSubstitution s sigma) (Linear.weakenContext s Gamma)) _ at h
    rw [substituteWeakeningContext, substituteWeakeningCommutes] at h
    simpa only [substituteContext, List.map_append, List.map_map, Function.comp_def, Linear.substituteFormula] using
      (Derives.blockL (allowed := allowed) h)
  | cut hcut _ _ ihA ihB =>
    intro H sigma
    simpa [substituteContext] using Derives.cut hcut (ihA sigma) (ihB sigma)

theorem instantiateExLeftPremise {G : List Ty} {s : Ty} {Gamma : Linear.Context N G}
    {A : Linear.Formula N (s :: G)} (term : Term G s) {C : Linear.Formula N G}
    (premise : Derives .free
      (Linear.instantiate s (freshTerm s) (Linear.weakenFormula s A) :: Linear.weakenContext s Gamma)
      (Linear.weakenFormula s C)) :
    Derives .free (Linear.instantiate s term A :: Gamma) C := by
  have h := substituteDerivation premise (instantiateSubstitution s term)
  change Derives .free
    (Linear.substituteFormula (instantiateSubstitution s term)
        (Linear.instantiate s (freshTerm s) (Linear.weakenFormula s A)) ::
      substituteContext (instantiateSubstitution s term) (Linear.weakenContext s Gamma))
    (Linear.substituteFormula (instantiateSubstitution s term) (Linear.weakenFormula s C)) at h
  rw [substituteFreshExistentialBody, instantiateWeakenContext, Linear.instantiateWeakenFormula] at h
  exact h

def CutsBelow (N : List Ty) (bound : Nat) : Prop :=
  forall {G : List Ty} {D : Linear.Context N G} {B C : Linear.Formula N G} {Gamma : Linear.Context N G},
    Linear.formulaSize B < bound -> Derives .free Gamma B ->
    Derives .free (B :: D) C -> Derives .free (Gamma ++ D) C

theorem allPrincipalReduction {G : List Ty} {D : Linear.Context N G} {s : Ty} {Gamma : Linear.Context N G}
    {A : Linear.Formula N (s :: G)} {C : Linear.Formula N G} (term : Term G s)
    (producer : Derives .free (Linear.weakenContext s Gamma) A)
    (consumer : Derives .free (Linear.instantiate s term A :: D) C)
    (smaller : CutsBelow N (Linear.formulaSize (Linear.Formula.all s A))) :
    Derives .free (Gamma ++ D) C := by
  have instantiated := substituteDerivation producer (instantiateSubstitution s term)
  change Derives .free
    (substituteContext (instantiateSubstitution s term) (Linear.weakenContext s Gamma))
    (Linear.substituteFormula (instantiateSubstitution s term) A) at instantiated
  rw [instantiateWeakenContext] at instantiated
  change Derives .free Gamma (Linear.instantiate s term A) at instantiated
  exact smaller (Linear.instantiateSmallerThanQuantifier s term A) instantiated consumer

theorem exPrincipalReduction {G : List Ty} {D : Linear.Context N G} {s : Ty} {Gamma : Linear.Context N G}
    {A : Linear.Formula N (s :: G)} {C : Linear.Formula N G} (term : Term G s)
    (producer : Derives .free Gamma (Linear.instantiate s term A))
    (consumer : Derives .free
      (Linear.instantiate s (freshTerm s) (Linear.weakenFormula s A) :: Linear.weakenContext s D)
      (Linear.weakenFormula s C))
    (smaller : CutsBelow N (Linear.formulaSize (Linear.Formula.ex s A))) :
    Derives .free (Gamma ++ D) C := by
  exact smaller (Linear.instantiateSmallerThanExistential s term A) producer
    (instantiateExLeftPremise term consumer)

/-- Remove an unused variable after a principal generic cut. This uses a
    nullary first-order symbol, and is valid for this fragment without
    history-dependent equality or freshness assumptions. -/
theorem restrictScope {G : List Ty} (s : Ty) {Gamma : Linear.Context N G} {C : Linear.Formula N G}
    {m : Mode} (proof : Derives m (Linear.weakenContext s Gamma) (Linear.weakenFormula s C)) :
    Derives m Gamma C := by
  let symbol : FunctionSymbol := {arity := 0, domain := Fin.elim0, result := s}
  let term : Term G s := .apply symbol (fun i => nomatch i)
  have back := substituteDerivation proof (instantiateSubstitution s term)
  simpa only [instantiateWeakenContext, Linear.instantiateWeakenFormula] using back

end Lucifer.Nominal.Synchronized
