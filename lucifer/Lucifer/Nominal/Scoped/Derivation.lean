import Lucifer.Nominal.Scoped.Syntax
import Lucifer.Nominal.Scoped.History
import Lucifer.FirstOrder.Derivation

namespace Lucifer.Nominal.Scoped
open FirstOrder
variable {N : List Ty}

inductive Derives (m : Mode) : {G : List Ty} -> History N G -> Context N G -> Formula N G -> Prop where
  | id {G : List Ty} {g : History N G} {A : Formula N G} : Derives m g [A] A
  | exchange {G : List Ty} {g : History N G} {Gamma Delta : Context N G} {C : Formula N G} :
      Gamma.Perm Delta -> Derives m g Gamma C -> Derives m g Delta C
  | oneR {G : List Ty} {g : History N G} : Derives m (G := G) g ([] : Context N G) Formula.one
  | oneL {G : List Ty} {g : History N G} {Gamma : Context N G} {C : Formula N G} :
      Derives m g Gamma C -> Derives m g (Formula.one :: Gamma) C
  | tensorR {G : List Ty} {g : History N G} {Gamma Delta : Context N G} {A B : Formula N G} :
      Derives m g Gamma A -> Derives m g Delta B -> Derives m g (Gamma ++ Delta) (Formula.tensor A B)
  | tensorL {G : List Ty} {g : History N G} {Gamma : Context N G} {A B C : Formula N G} :
      Derives m g (A :: B :: Gamma) C -> Derives m g (Formula.tensor A B :: Gamma) C
  | lolliR {G : List Ty} {g : History N G} {Gamma : Context N G} {A B : Formula N G} :
      Derives m g (A :: Gamma) B -> Derives m g Gamma (Formula.lolli A B)
  | lolliL {G : List Ty} {g : History N G} {Gamma Delta : Context N G} {A B C : Formula N G} :
      Derives m g Gamma A -> Derives m g (B :: Delta) C ->
      Derives m g (Formula.lolli A B :: Gamma ++ Delta) C
  | withR {G : List Ty} {g : History N G} {Gamma : Context N G} {A B : Formula N G} :
      Derives m g Gamma A -> Derives m g Gamma B -> Derives m g Gamma (Formula.conj A B)
  | withL1 {G : List Ty} {g : History N G} {Gamma : Context N G} {A B C : Formula N G} :
      Derives m g (A :: Gamma) C -> Derives m g (Formula.conj A B :: Gamma) C
  | withL2 {G : List Ty} {g : History N G} {Gamma : Context N G} {A B C : Formula N G} :
      Derives m g (B :: Gamma) C -> Derives m g (Formula.conj A B :: Gamma) C
  | plusR1 {G : List Ty} {g : History N G} {Gamma : Context N G} {A B : Formula N G} :
      Derives m g Gamma A -> Derives m g Gamma (Formula.plus A B)
  | plusR2 {G : List Ty} {g : History N G} {Gamma : Context N G} {A B : Formula N G} :
      Derives m g Gamma B -> Derives m g Gamma (Formula.plus A B)
  | plusL {G : List Ty} {g : History N G} {Gamma : Context N G} {A B C : Formula N G} :
      Derives m g (A :: Gamma) C -> Derives m g (B :: Gamma) C ->
      Derives m g (Formula.plus A B :: Gamma) C
  | topR {G : List Ty} {g : History N G} {Gamma : Context N G} : Derives m g Gamma Formula.top
  | zeroL {G : List Ty} {g : History N G} {Gamma : Context N G} {C : Formula N G} :
      Derives m g (Formula.zero :: Gamma) C
  | promote {G : List Ty} {g : History N G} {Gamma : Context N G} {A : Formula N G} :
      Reusable Gamma -> Derives m g Gamma A -> Derives m g Gamma (Formula.bang A)
  | derelict {G : List Ty} {g : History N G} {Gamma : Context N G} {A C : Formula N G} :
      Derives m g (A :: Gamma) C -> Derives m g (Formula.bang A :: Gamma) C
  | weaken {G : List Ty} {g : History N G} {Gamma : Context N G} {A C : Formula N G} :
      Derives m g Gamma C -> Derives m g (Formula.bang A :: Gamma) C
  | contract {G : List Ty} {g : History N G} {Gamma : Context N G} {A C : Formula N G} :
      Derives m g (Formula.bang A :: Formula.bang A :: Gamma) C ->
      Derives m g (Formula.bang A :: Gamma) C
  | allR {G : List Ty} {g : History N G} {Gamma : Context N G} {s : Ty} {A : Formula N (s :: G)} :
      Derives m (.ordinary s g) (weakenContext s Gamma) A -> Derives m g Gamma (Formula.all s A)
  | allL {G : List Ty} {g : History N G} {Gamma : Context N G} {s : Ty} {A : Formula N (s :: G)}
      {t : Term G s} {C : Formula N G} :
      Derives m g (instantiate s t A :: Gamma) C -> Derives m g (Formula.all s A :: Gamma) C
  | exR {G : List Ty} {g : History N G} {Gamma : Context N G} {s : Ty} {A : Formula N (s :: G)} {t : Term G s} :
      Derives m g Gamma (instantiate s t A) -> Derives m g Gamma (Formula.ex s A)
  | exL {G : List Ty} {g : History N G} {Gamma : Context N G} {s : Ty} {A : Formula N (s :: G)} {C : Formula N G} :
      Derives m (.ordinary s g) (instantiate s (freshTerm s) (weakenFormula s A) ::
        weakenContext s Gamma) (weakenFormula s C) -> Derives m g (Formula.ex s A :: Gamma) C
  | nablaR {G : List Ty} {g : History N G} {Gamma : Context N G} {s : Ty} {allowed : List.Mem s N}
      {A : Formula N (s :: G)} :
      Derives m (.fresh s allowed g) (weakenContext s Gamma) A -> Derives m g Gamma (Formula.nabla s allowed A)
  | nablaL {G : List Ty} {g : History N G} {Gamma : Context N G} {s : Ty} {allowed : List.Mem s N}
      {A : Formula N (s :: G)} {C : Formula N G} :
      Derives m (.fresh s allowed g) (A :: weakenContext s Gamma) (weakenFormula s C) ->
      Derives m g (Formula.nabla s allowed A :: Gamma) C
  | generic {G : List Ty} {g : History N G} {Gamma : Context N G} {s : Ty} {allowed : List.Mem s N}
      {A B : Formula N (s :: G)} :
      Derives m (.fresh s allowed g) (A :: weakenContext s Gamma) B ->
      Derives m g (Formula.nabla s allowed A :: Gamma) (Formula.nabla s allowed B)
  | blockR {G : List Ty} {g : History N G} {Gamma : Context N G} {s : Ty} {allowed : List.Mem s N}
      {bodies : Context N (s :: G)} {B : Formula N (s :: G)} :
      Derives m (.fresh s allowed g) (bodies ++ weakenContext s Gamma) B ->
      Derives m g (bodies.map (Formula.nabla s allowed) ++ Gamma) (.nabla s allowed B)
  | blockL {G : List Ty} {g : History N G} {Gamma : Context N G} {s : Ty} {allowed : List.Mem s N}
      {bodies : Context N (s :: G)} {C : Formula N G} :
      Derives m (.fresh s allowed g) (bodies ++ weakenContext s Gamma) (weakenFormula s C) ->
      Derives m g (bodies.map (Formula.nabla s allowed) ++ Gamma) C
  | freshR {G : List Ty} {g : History N G} {s t} {allowed : List.Mem s N}
      {n : Term G s} {value : Term G t} {Gamma : Context N G} :
      Apart g allowed n value -> Derives m g Gamma .one -> Derives m g Gamma (.fresh s allowed n value)
  | equalR {G : List Ty} {g : History N G} {s} (t : Term G s) {Gamma : Context N G} :
      Derives m g Gamma .one -> Derives m g Gamma (.equal t t)
  | freshL {G : List Ty} {g : History N G} {s t} {allowed : List.Mem s N}
      {n : Term G s} {value : Term G t} {Gamma : Context N G} {C : Formula N G} :
      Derives m g Gamma C -> Derives m g (.fresh s allowed n value :: Gamma) C
  | equalL {G : List Ty} {g : History N G} {s} {t u : Term G s}
      {Gamma : Context N G} {C : Formula N G} :
      Derives m g Gamma C -> Derives m g (.equal t u :: Gamma) C
  | cut {G : List Ty} {g : History N G} {Gamma Delta : Context N G} {A C : Formula N G} :
      m = .full -> Derives m g Gamma A -> Derives m g (A :: Delta) C -> Derives m g (Gamma ++ Delta) C

abbrev Provable {G : List Ty} := Derives (N := N) .full (G := G)
abbrev CutFree {G : List Ty} := Derives (N := N) .free (G := G)

/-- A proof without cut is accepted in either mode. -/
theorem Derives.ofCutFree {G : List Ty} {g : History N G} {D : Context N G} {A : Formula N G}
    (p : CutFree g D A) (m : Mode) : Derives m g D A := by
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
  | freshR h _ ih => exact .freshR h ih
  | equalR t _ ih => exact .equalR t ih
  | freshL _ ih => exact .freshL ih
  | equalL _ ih => exact .equalL ih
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

theorem substituteNablaContext {G H : List Ty} (s : Ty) (allowed : List.Mem s N)
    (sigma : Substitution G H) (bodies : Context N (s :: G)) :
    substituteContext sigma (bodies.map (Formula.nabla s allowed)) =
      (substituteContext (liftSubstitution s sigma) bodies).map (Formula.nabla s allowed) := by
  simp only [substituteContext, List.map_map, Function.comp_def, substituteFormula]

theorem substituteDerivation {G : List Ty} {m : Mode} {g : History N G}
    {Gamma : Context N G} {C : Formula N G} (proof : Derives m g Gamma C) :
    forall {H : List Ty} {h : History N H} (sigma : History.Map g h),
      Derives m h (substituteContext sigma.terms Gamma) (substituteFormula sigma.terms C) := by
  induction proof with
  | id =>
    intro H htarget sigma
    exact .id
  | exchange perm _ ih =>
    intro H htarget sigma
    exact .exchange (perm.map (substituteFormula sigma.terms)) (ih sigma)
  | oneR =>
    intro H htarget sigma
    exact .oneR
  | oneL _ ih =>
    intro H htarget sigma
    simpa [substituteContext, substituteFormula] using Derives.oneL (ih sigma)
  | tensorR _ _ ihA ihB =>
    intro H htarget sigma
    simpa [substituteContext, substituteFormula] using Derives.tensorR (ihA sigma) (ihB sigma)
  | tensorL _ ih =>
    intro H htarget sigma
    simpa [substituteContext, substituteFormula] using Derives.tensorL (ih sigma)
  | lolliR _ ih =>
    intro H htarget sigma
    simpa [substituteContext, substituteFormula] using Derives.lolliR (ih sigma)
  | lolliL _ _ ihA ihB =>
    intro H htarget sigma
    simpa [substituteContext, substituteFormula] using Derives.lolliL (ihA sigma) (ihB sigma)
  | withR _ _ ihA ihB =>
    intro H htarget sigma
    simpa [substituteContext, substituteFormula] using Derives.withR (ihA sigma) (ihB sigma)
  | withL1 _ ih =>
    intro H htarget sigma
    simpa [substituteContext, substituteFormula] using Derives.withL1 (ih sigma)
  | withL2 _ ih =>
    intro H htarget sigma
    simpa [substituteContext, substituteFormula] using Derives.withL2 (ih sigma)
  | plusR1 _ ih =>
    intro H htarget sigma
    simpa [substituteContext, substituteFormula] using Derives.plusR1 (ih sigma)
  | plusR2 _ ih =>
    intro H htarget sigma
    simpa [substituteContext, substituteFormula] using Derives.plusR2 (ih sigma)
  | plusL _ _ ihA ihB =>
    intro H htarget sigma
    simpa [substituteContext, substituteFormula] using Derives.plusL (ihA sigma) (ihB sigma)
  | topR =>
    intro H htarget sigma
    exact .topR
  | zeroL =>
    intro H htarget sigma
    exact .zeroL
  | promote reusable _ ih =>
    intro H htarget sigma
    exact .promote (reusableSubstitute sigma.terms reusable) (ih sigma)
  | derelict _ ih =>
    intro H htarget sigma
    simpa [substituteContext, substituteFormula] using Derives.derelict (ih sigma)
  | weaken _ ih =>
    intro H htarget sigma
    simpa [substituteContext, substituteFormula] using Derives.weaken (ih sigma)
  | contract _ ih =>
    intro H htarget sigma
    simpa [substituteContext, substituteFormula] using Derives.contract (ih sigma)
  | allR _ ih =>
    intro H htarget sigma
    have h := ih (History.Map.liftOrdinary _ sigma)
    simp only [History.Map.terms] at h
    rw [substituteWeakeningContext] at h
    simpa [substituteContext, substituteFormula] using Derives.allR h
  | allL _ ih =>
    intro H htarget sigma
    exact Derives.allL (by
      simpa [substituteContext, substituteFormula, substituteInstantiate] using ih sigma)
  | exR _ ih =>
    intro H htarget sigma
    exact Derives.exR (by
      simpa [substituteContext, substituteFormula, substituteInstantiate] using ih sigma)
  | exL _ ih =>
    intro H htarget sigma
    have h := ih (History.Map.liftOrdinary _ sigma)
    change Derives m (.ordinary _ htarget)
      (substituteFormula (History.Map.liftOrdinary _ sigma).terms
        (instantiate _ (freshTerm _) (weakenFormula _ _)) ::
        substituteContext (History.Map.liftOrdinary _ sigma).terms (weakenContext _ _))
      (substituteFormula (History.Map.liftOrdinary _ sigma).terms (weakenFormula _ _)) at h
    simp only [History.Map.terms] at h
    rw [substituteInstantiate, substituteFreshTerm, substituteWeakeningCommutes,
      substituteWeakeningContext, substituteWeakeningCommutes] at h
    exact Derives.exL h
  | nablaR _ ih =>
    intro H htarget sigma
    exact .nablaR (by simpa only [History.Map.terms, substituteWeakeningContext] using ih (History.Map.liftFresh _ _ sigma))
  | nablaL _ ih =>
    intro H htarget sigma
    have h := ih (History.Map.liftFresh _ _ sigma)
    change Derives m (.fresh _ _ htarget) (substituteFormula (History.Map.liftFresh _ _ sigma).terms _ ::
      substituteContext (History.Map.liftFresh _ _ sigma).terms (weakenContext _ _))
      (substituteFormula (History.Map.liftFresh _ _ sigma).terms (weakenFormula _ _)) at h
    simp only [History.Map.terms] at h
    rw [substituteWeakeningContext, substituteWeakeningCommutes] at h
    exact .nablaL h
  | generic _ ih =>
    intro H htarget sigma
    have h := ih (History.Map.liftFresh _ _ sigma)
    change Derives m (.fresh _ _ htarget) (substituteFormula (History.Map.liftFresh _ _ sigma).terms _ ::
      substituteContext (History.Map.liftFresh _ _ sigma).terms (weakenContext _ _)) _ at h
    simp only [History.Map.terms] at h
    rw [substituteWeakeningContext] at h
    exact .generic h
  | @blockR G g Gamma s allowed bodies B _ ih =>
    intro H htarget sigma
    have h := ih (History.Map.liftFresh s allowed sigma)
    change Derives m (.fresh s allowed htarget) (substituteContext (History.Map.liftFresh s allowed sigma).terms (bodies ++ weakenContext s Gamma)) _ at h
    simp only [substituteContext, List.map_append] at h
    change Derives m (.fresh s allowed htarget) (substituteContext (History.Map.liftFresh s allowed sigma).terms bodies ++
      substituteContext (History.Map.liftFresh s allowed sigma).terms (weakenContext s Gamma)) _ at h
    simp only [History.Map.terms] at h
    rw [substituteWeakeningContext] at h
    simpa only [substituteContext, List.map_append, List.map_map, Function.comp_def, substituteFormula] using
      (Derives.blockR (allowed := allowed) h)
  | @blockL G g Gamma s allowed bodies C _ ih =>
    intro H htarget sigma
    have h := ih (History.Map.liftFresh s allowed sigma)
    change Derives m (.fresh s allowed htarget) (substituteContext (History.Map.liftFresh s allowed sigma).terms (bodies ++ weakenContext s Gamma))
      (substituteFormula (History.Map.liftFresh s allowed sigma).terms (weakenFormula s C)) at h
    simp only [substituteContext, List.map_append] at h
    change Derives m (.fresh s allowed htarget) (substituteContext (History.Map.liftFresh s allowed sigma).terms bodies ++
      substituteContext (History.Map.liftFresh s allowed sigma).terms (weakenContext s Gamma)) _ at h
    simp only [History.Map.terms] at h
    rw [substituteWeakeningContext, substituteWeakeningCommutes] at h
    simpa only [substituteContext, List.map_append, List.map_map, Function.comp_def, substituteFormula] using
      (Derives.blockL (allowed := allowed) h)
  | freshR evidence _ ih =>
    intro H htarget sigma
    exact .freshR (.transport sigma evidence) (ih sigma)
  | equalR t _ ih =>
    intro H htarget sigma
    exact .equalR (substitute sigma.terms t) (ih sigma)
  | freshL _ ih => intro H htarget sigma; exact .freshL (ih sigma)
  | equalL _ ih => intro H htarget sigma; exact .equalL (ih sigma)
  | cut hcut _ _ ihA ihB =>
    intro H htarget sigma
    simpa [substituteContext] using Derives.cut hcut (ihA sigma) (ihB sigma)

end Lucifer.Nominal.Scoped
