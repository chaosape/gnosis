import Lucifer.Nominal.Constraints.Conflict
import Lucifer.FirstOrder.Derivation

namespace Lucifer.Nominal.Constraints
open FirstOrder Scoped
variable {N : List Ty}

inductive Derives (m : Mode) : {G : List Ty} -> Scoped.History N G -> Scoped.Context N G -> Scoped.Formula N G -> Prop where
  | id {G : List Ty} {g : Scoped.History N G} {A : Scoped.Formula N G} : Derives m g [A] A
  | exchange {G : List Ty} {g : Scoped.History N G} {Gamma Delta : Scoped.Context N G} {C : Scoped.Formula N G} :
      Gamma.Perm Delta -> Derives m g Gamma C -> Derives m g Delta C
  | oneR {G : List Ty} {g : Scoped.History N G} : Derives m (G := G) g ([] : Scoped.Context N G) Scoped.Formula.one
  | oneL {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {C : Scoped.Formula N G} :
      Derives m g Gamma C -> Derives m g (Scoped.Formula.one :: Gamma) C
  | tensorR {G : List Ty} {g : Scoped.History N G} {Gamma Delta : Scoped.Context N G} {A B : Scoped.Formula N G} :
      Derives m g Gamma A -> Derives m g Delta B -> Derives m g (Gamma ++ Delta) (Scoped.Formula.tensor A B)
  | tensorL {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {A B C : Scoped.Formula N G} :
      Derives m g (A :: B :: Gamma) C -> Derives m g (Scoped.Formula.tensor A B :: Gamma) C
  | lolliR {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {A B : Scoped.Formula N G} :
      Derives m g (A :: Gamma) B -> Derives m g Gamma (Scoped.Formula.lolli A B)
  | lolliL {G : List Ty} {g : Scoped.History N G} {Gamma Delta : Scoped.Context N G} {A B C : Scoped.Formula N G} :
      Derives m g Gamma A -> Derives m g (B :: Delta) C ->
      Derives m g (Scoped.Formula.lolli A B :: Gamma ++ Delta) C
  | withR {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {A B : Scoped.Formula N G} :
      Derives m g Gamma A -> Derives m g Gamma B -> Derives m g Gamma (Scoped.Formula.conj A B)
  | withL1 {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {A B C : Scoped.Formula N G} :
      Derives m g (A :: Gamma) C -> Derives m g (Scoped.Formula.conj A B :: Gamma) C
  | withL2 {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {A B C : Scoped.Formula N G} :
      Derives m g (B :: Gamma) C -> Derives m g (Scoped.Formula.conj A B :: Gamma) C
  | plusR1 {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {A B : Scoped.Formula N G} :
      Derives m g Gamma A -> Derives m g Gamma (Scoped.Formula.plus A B)
  | plusR2 {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {A B : Scoped.Formula N G} :
      Derives m g Gamma B -> Derives m g Gamma (Scoped.Formula.plus A B)
  | plusL {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {A B C : Scoped.Formula N G} :
      Derives m g (A :: Gamma) C -> Derives m g (B :: Gamma) C ->
      Derives m g (Scoped.Formula.plus A B :: Gamma) C
  | topR {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} : Derives m g Gamma Scoped.Formula.top
  | zeroL {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {C : Scoped.Formula N G} :
      Derives m g (Scoped.Formula.zero :: Gamma) C
  | promote {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {A : Scoped.Formula N G} :
      Scoped.Reusable Gamma -> Derives m g Gamma A -> Derives m g Gamma (Scoped.Formula.bang A)
  | derelict {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {A C : Scoped.Formula N G} :
      Derives m g (A :: Gamma) C -> Derives m g (Scoped.Formula.bang A :: Gamma) C
  | weaken {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {A C : Scoped.Formula N G} :
      Derives m g Gamma C -> Derives m g (Scoped.Formula.bang A :: Gamma) C
  | contract {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {A C : Scoped.Formula N G} :
      Derives m g (Scoped.Formula.bang A :: Scoped.Formula.bang A :: Gamma) C ->
      Derives m g (Scoped.Formula.bang A :: Gamma) C
  | allR {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {s : Ty} {A : Scoped.Formula N (s :: G)} :
      Derives m (.ordinary s g) (Scoped.weakenContext s Gamma) A -> Derives m g Gamma (Scoped.Formula.all s A)
  | allL {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {s : Ty} {A : Scoped.Formula N (s :: G)}
      {t : Term G s} {C : Scoped.Formula N G} :
      Derives m g (Scoped.instantiate s t A :: Gamma) C -> Derives m g (Scoped.Formula.all s A :: Gamma) C
  | exR {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {s : Ty} {A : Scoped.Formula N (s :: G)} {t : Term G s} :
      Derives m g Gamma (Scoped.instantiate s t A) -> Derives m g Gamma (Scoped.Formula.ex s A)
  | exL {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {s : Ty} {A : Scoped.Formula N (s :: G)} {C : Scoped.Formula N G} :
      Derives m (.ordinary s g) (Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s A) ::
        Scoped.weakenContext s Gamma) (Scoped.weakenFormula s C) -> Derives m g (Scoped.Formula.ex s A :: Gamma) C
  | nablaR {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {s : Ty} {allowed : List.Mem s N}
      {A : Scoped.Formula N (s :: G)} :
      Derives m (.fresh s allowed g) (Scoped.weakenContext s Gamma) A -> Derives m g Gamma (Scoped.Formula.nabla s allowed A)
  | nablaL {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {s : Ty} {allowed : List.Mem s N}
      {A : Scoped.Formula N (s :: G)} {C : Scoped.Formula N G} :
      Derives m (.fresh s allowed g) (A :: Scoped.weakenContext s Gamma) (Scoped.weakenFormula s C) ->
      Derives m g (Scoped.Formula.nabla s allowed A :: Gamma) C
  | generic {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {s : Ty} {allowed : List.Mem s N}
      {A B : Scoped.Formula N (s :: G)} :
      Derives m (.fresh s allowed g) (A :: Scoped.weakenContext s Gamma) B ->
      Derives m g (Scoped.Formula.nabla s allowed A :: Gamma) (Scoped.Formula.nabla s allowed B)
  | blockR {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {s : Ty} {allowed : List.Mem s N}
      {bodies : Scoped.Context N (s :: G)} {B : Scoped.Formula N (s :: G)} :
      Derives m (.fresh s allowed g) (bodies ++ Scoped.weakenContext s Gamma) B ->
      Derives m g (bodies.map (Scoped.Formula.nabla s allowed) ++ Gamma) (.nabla s allowed B)
  | blockL {G : List Ty} {g : Scoped.History N G} {Gamma : Scoped.Context N G} {s : Ty} {allowed : List.Mem s N}
      {bodies : Scoped.Context N (s :: G)} {C : Scoped.Formula N G} :
      Derives m (.fresh s allowed g) (bodies ++ Scoped.weakenContext s Gamma) (Scoped.weakenFormula s C) ->
      Derives m g (bodies.map (Scoped.Formula.nabla s allowed) ++ Gamma) C
  | freshR {G : List Ty} {g : Scoped.History N G} {s t} {allowed : List.Mem s N}
      {n : Term G s} {value : Term G t} {Gamma : Scoped.Context N G} :
      Scoped.Apart g allowed n value -> Derives m g Gamma .one -> Derives m g Gamma (.fresh s allowed n value)
  | equalR {G : List Ty} {g : Scoped.History N G} {s} (t : Term G s) {Gamma : Scoped.Context N G} :
      Derives m g Gamma .one -> Derives m g Gamma (.equal t t)
  | freshL {G : List Ty} {g : Scoped.History N G} {s t} {allowed : List.Mem s N}
      {n : Term G s} {value : Term G t} {Gamma : Scoped.Context N G} {C : Scoped.Formula N G} :
      Derives m g Gamma C -> Derives m g (.fresh s allowed n value :: Gamma) C
  | equalL {G : List Ty} {g : Scoped.History N G} {s} {t u : Term G s}
      {Gamma : Scoped.Context N G} {C : Scoped.Formula N G} :
      Derives m g Gamma C -> Derives m g (.equal t u :: Gamma) C
  | equalFreshL {G : List Ty} {g : Scoped.History N G} {s} {allowed : List.Mem s N}
      {n v : Term G s} {C : Scoped.Formula N G} {Gamma : Scoped.Context N G} :
      Derives m g (.equal n v :: .fresh s allowed n v :: Gamma) C
  | conflictL {G : List Ty} {g : Scoped.History N G} {A C : Scoped.Formula N G} {Gamma : Scoped.Context N G} :
      Conflict g A -> Derives m g (A :: Gamma) C
  | cut {G : List Ty} {g : Scoped.History N G} {Gamma Delta : Scoped.Context N G} {A C : Scoped.Formula N G} :
      m = .full -> Derives m g Gamma A -> Derives m g (A :: Delta) C -> Derives m g (Gamma ++ Delta) C

abbrev Provable {G : List Ty} := Derives (N := N) .full (G := G)
abbrev CutFree {G : List Ty} := Derives (N := N) .free (G := G)

/-- A proof without cut is accepted in either mode. -/
theorem Derives.ofCutFree {G : List Ty} {g : Scoped.History N G} {D : Scoped.Context N G} {A : Scoped.Formula N G}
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
  | equalFreshL => exact .equalFreshL
  | conflictL p => exact .conflictL p
  | cut eq => cases eq

def substituteContext {G H : List Ty} (sigma : Substitution G H) (Gamma : Scoped.Context N G) :
    Scoped.Context N H := Gamma.map (Scoped.substituteFormula sigma)

theorem reusableSubstitute {G H : List Ty} (sigma : Substitution G H)
    {Gamma : Scoped.Context N G} (reusable : Scoped.Reusable Gamma) :
    Scoped.Reusable (substituteContext sigma Gamma) := by
  intro A hA
  cases List.mem_map.mp hA with
  | intro B h =>
    cases h with
    | intro hB hEq =>
      subst A
      cases reusable B hB with
      | intro C hBC =>
        subst B
        exact Exists.intro (Scoped.substituteFormula sigma C) rfl

@[simp] theorem substituteWeakeningCommutes {G H : List Ty} (sigma : Substitution G H)
    (s : Ty) (A : Scoped.Formula N G) :
    Scoped.substituteFormula (liftSubstitution s sigma) (Scoped.weakenFormula s A) =
      Scoped.weakenFormula s (Scoped.substituteFormula sigma A) := by
  unfold Scoped.weakenFormula
  calc
    Scoped.substituteFormula (liftSubstitution s sigma)
        (Scoped.substituteFormula (weakeningSubstitution s) A) =
        Scoped.substituteFormula
          (composeSubstitution (weakeningSubstitution s) (liftSubstitution s sigma)) A :=
      Scoped.substituteFormulaComposition _ _ A
    _ = Scoped.substituteFormula
        (composeSubstitution sigma (weakeningSubstitution s)) A := by
      congr 1
      funext ty i h
      change substitute (liftSubstitution s sigma) (weaken s (Term.var i h)) =
        substitute (weakeningSubstitution s) (sigma ty i h)
      rw [substituteByWeakening]
      exact substituteWeaken sigma s (Term.var i h)
    _ = Scoped.substituteFormula (weakeningSubstitution s) (Scoped.substituteFormula sigma A) :=
      (Scoped.substituteFormulaComposition _ _ A).symm

@[simp] theorem substituteWeakeningContext {G H : List Ty} (sigma : Substitution G H)
    (s : Ty) (Gamma : Scoped.Context N G) :
    substituteContext (liftSubstitution s sigma) (Scoped.weakenContext s Gamma) =
      Scoped.weakenContext s (substituteContext sigma Gamma) := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    change Scoped.substituteFormula (liftSubstitution s sigma) (Scoped.weakenFormula s A) ::
        substituteContext (liftSubstitution s sigma) (Scoped.weakenContext s Gamma) =
      Scoped.weakenFormula s (Scoped.substituteFormula sigma A) ::
        Scoped.weakenContext s (substituteContext sigma Gamma)
    rw [substituteWeakeningCommutes, ih]

theorem substituteFreshExistentialBody {G : List Ty} (s : Ty)
    (term : Term G s) (body : Scoped.Formula N (s :: G)) :
    Scoped.substituteFormula (instantiateSubstitution s term)
        (Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s body)) = Scoped.instantiate s term body := by
  rw [Scoped.substituteInstantiate]
  have hterm : substitute (instantiateSubstitution s term) (freshTerm s) = term := by
    change instantiateSubstitution s term s 0 rfl = term
    exact instantiateSubstitutionZero s term
  rw [hterm, substituteWeakeningCommutes]
  simpa [Scoped.instantiate] using
    (Scoped.instantiateWeakenFormula s term (Scoped.substituteFormula (instantiateSubstitution s term) body))

theorem instantiateWeakenContext {G : List Ty} (s : Ty) (term : Term G s)
    (Gamma : Scoped.Context N G) :
    substituteContext (instantiateSubstitution s term) (Scoped.weakenContext s Gamma) = Gamma := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    simp only [Scoped.weakenContext, substituteContext, List.map_cons]
    rw [Scoped.instantiateWeakenFormula]
    exact congrArg (List.cons A) ih

theorem substituteNablaContext {G H : List Ty} (s : Ty) (allowed : List.Mem s N)
    (sigma : Substitution G H) (bodies : Scoped.Context N (s :: G)) :
    substituteContext sigma (bodies.map (Scoped.Formula.nabla s allowed)) =
      (substituteContext (liftSubstitution s sigma) bodies).map (Scoped.Formula.nabla s allowed) := by
  simp only [substituteContext, List.map_map, Function.comp_def, Scoped.substituteFormula]

theorem substituteDerivation {G : List Ty} {m : Mode} {g : Scoped.History N G}
    {Gamma : Scoped.Context N G} {C : Scoped.Formula N G} (proof : Derives m g Gamma C) :
    forall {H : List Ty} {h : Scoped.History N H} (sigma : Scoped.History.Map g h),
      Derives m h (substituteContext sigma.terms Gamma) (Scoped.substituteFormula sigma.terms C) := by
  induction proof with
  | id =>
    intro H htarget sigma
    exact .id
  | exchange perm _ ih =>
    intro H htarget sigma
    exact .exchange (perm.map (Scoped.substituteFormula sigma.terms)) (ih sigma)
  | oneR =>
    intro H htarget sigma
    exact .oneR
  | oneL _ ih =>
    intro H htarget sigma
    simpa [substituteContext, Scoped.substituteFormula] using Derives.oneL (ih sigma)
  | tensorR _ _ ihA ihB =>
    intro H htarget sigma
    simpa [substituteContext, Scoped.substituteFormula] using Derives.tensorR (ihA sigma) (ihB sigma)
  | tensorL _ ih =>
    intro H htarget sigma
    simpa [substituteContext, Scoped.substituteFormula] using Derives.tensorL (ih sigma)
  | lolliR _ ih =>
    intro H htarget sigma
    simpa [substituteContext, Scoped.substituteFormula] using Derives.lolliR (ih sigma)
  | lolliL _ _ ihA ihB =>
    intro H htarget sigma
    simpa [substituteContext, Scoped.substituteFormula] using Derives.lolliL (ihA sigma) (ihB sigma)
  | withR _ _ ihA ihB =>
    intro H htarget sigma
    simpa [substituteContext, Scoped.substituteFormula] using Derives.withR (ihA sigma) (ihB sigma)
  | withL1 _ ih =>
    intro H htarget sigma
    simpa [substituteContext, Scoped.substituteFormula] using Derives.withL1 (ih sigma)
  | withL2 _ ih =>
    intro H htarget sigma
    simpa [substituteContext, Scoped.substituteFormula] using Derives.withL2 (ih sigma)
  | plusR1 _ ih =>
    intro H htarget sigma
    simpa [substituteContext, Scoped.substituteFormula] using Derives.plusR1 (ih sigma)
  | plusR2 _ ih =>
    intro H htarget sigma
    simpa [substituteContext, Scoped.substituteFormula] using Derives.plusR2 (ih sigma)
  | plusL _ _ ihA ihB =>
    intro H htarget sigma
    simpa [substituteContext, Scoped.substituteFormula] using Derives.plusL (ihA sigma) (ihB sigma)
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
    simpa [substituteContext, Scoped.substituteFormula] using Derives.derelict (ih sigma)
  | weaken _ ih =>
    intro H htarget sigma
    simpa [substituteContext, Scoped.substituteFormula] using Derives.weaken (ih sigma)
  | contract _ ih =>
    intro H htarget sigma
    simpa [substituteContext, Scoped.substituteFormula] using Derives.contract (ih sigma)
  | allR _ ih =>
    intro H htarget sigma
    have h := ih (Scoped.History.Map.liftOrdinary _ sigma)
    simp only [Scoped.History.Map.terms] at h
    rw [substituteWeakeningContext] at h
    simpa [substituteContext, Scoped.substituteFormula] using Derives.allR h
  | allL _ ih =>
    intro H htarget sigma
    exact Derives.allL (by
      simpa [substituteContext, Scoped.substituteFormula, Scoped.substituteInstantiate] using ih sigma)
  | exR _ ih =>
    intro H htarget sigma
    exact Derives.exR (by
      simpa [substituteContext, Scoped.substituteFormula, Scoped.substituteInstantiate] using ih sigma)
  | exL _ ih =>
    intro H htarget sigma
    have h := ih (Scoped.History.Map.liftOrdinary _ sigma)
    change Derives m (.ordinary _ htarget)
      (Scoped.substituteFormula (Scoped.History.Map.liftOrdinary _ sigma).terms
        (Scoped.instantiate _ (freshTerm _) (Scoped.weakenFormula _ _)) ::
        substituteContext (Scoped.History.Map.liftOrdinary _ sigma).terms (Scoped.weakenContext _ _))
      (Scoped.substituteFormula (Scoped.History.Map.liftOrdinary _ sigma).terms (Scoped.weakenFormula _ _)) at h
    simp only [Scoped.History.Map.terms] at h
    rw [Scoped.substituteInstantiate, substituteFreshTerm, substituteWeakeningCommutes,
      substituteWeakeningContext, substituteWeakeningCommutes] at h
    exact Derives.exL h
  | nablaR _ ih =>
    intro H htarget sigma
    exact .nablaR (by simpa only [Scoped.History.Map.terms, substituteWeakeningContext] using ih (Scoped.History.Map.liftFresh _ _ sigma))
  | nablaL _ ih =>
    intro H htarget sigma
    have h := ih (Scoped.History.Map.liftFresh _ _ sigma)
    change Derives m (.fresh _ _ htarget) (Scoped.substituteFormula (Scoped.History.Map.liftFresh _ _ sigma).terms _ ::
      substituteContext (Scoped.History.Map.liftFresh _ _ sigma).terms (Scoped.weakenContext _ _))
      (Scoped.substituteFormula (Scoped.History.Map.liftFresh _ _ sigma).terms (Scoped.weakenFormula _ _)) at h
    simp only [Scoped.History.Map.terms] at h
    rw [substituteWeakeningContext, substituteWeakeningCommutes] at h
    exact .nablaL h
  | generic _ ih =>
    intro H htarget sigma
    have h := ih (Scoped.History.Map.liftFresh _ _ sigma)
    change Derives m (.fresh _ _ htarget) (Scoped.substituteFormula (Scoped.History.Map.liftFresh _ _ sigma).terms _ ::
      substituteContext (Scoped.History.Map.liftFresh _ _ sigma).terms (Scoped.weakenContext _ _)) _ at h
    simp only [Scoped.History.Map.terms] at h
    rw [substituteWeakeningContext] at h
    exact .generic h
  | @blockR G g Gamma s allowed bodies B _ ih =>
    intro H htarget sigma
    have h := ih (Scoped.History.Map.liftFresh s allowed sigma)
    change Derives m (.fresh s allowed htarget) (substituteContext (Scoped.History.Map.liftFresh s allowed sigma).terms (bodies ++ Scoped.weakenContext s Gamma)) _ at h
    simp only [substituteContext, List.map_append] at h
    change Derives m (.fresh s allowed htarget) (substituteContext (Scoped.History.Map.liftFresh s allowed sigma).terms bodies ++
      substituteContext (Scoped.History.Map.liftFresh s allowed sigma).terms (Scoped.weakenContext s Gamma)) _ at h
    simp only [Scoped.History.Map.terms] at h
    rw [substituteWeakeningContext] at h
    simpa only [substituteContext, List.map_append, List.map_map, Function.comp_def, Scoped.substituteFormula] using
      (Derives.blockR (allowed := allowed) h)
  | @blockL G g Gamma s allowed bodies C _ ih =>
    intro H htarget sigma
    have h := ih (Scoped.History.Map.liftFresh s allowed sigma)
    change Derives m (.fresh s allowed htarget) (substituteContext (Scoped.History.Map.liftFresh s allowed sigma).terms (bodies ++ Scoped.weakenContext s Gamma))
      (Scoped.substituteFormula (Scoped.History.Map.liftFresh s allowed sigma).terms (Scoped.weakenFormula s C)) at h
    simp only [substituteContext, List.map_append] at h
    change Derives m (.fresh s allowed htarget) (substituteContext (Scoped.History.Map.liftFresh s allowed sigma).terms bodies ++
      substituteContext (Scoped.History.Map.liftFresh s allowed sigma).terms (Scoped.weakenContext s Gamma)) _ at h
    simp only [Scoped.History.Map.terms] at h
    rw [substituteWeakeningContext, substituteWeakeningCommutes] at h
    simpa only [substituteContext, List.map_append, List.map_map, Function.comp_def, Scoped.substituteFormula] using
      (Derives.blockL (allowed := allowed) h)
  | freshR evidence _ ih =>
    intro H htarget sigma
    exact .freshR (.transport sigma evidence) (ih sigma)
  | equalR t _ ih =>
    intro H htarget sigma
    exact .equalR (substitute sigma.terms t) (ih sigma)
  | freshL _ ih => intro H htarget sigma; exact .freshL (ih sigma)
  | equalL _ ih => intro H htarget sigma; exact .equalL (ih sigma)
  | equalFreshL => intro H htarget sigma; exact .equalFreshL
  | conflictL p => intro H htarget sigma; exact .conflictL (p.substitute sigma)
  | cut hcut _ _ ihA ihB =>
    intro H htarget sigma
    simpa [substituteContext] using Derives.cut hcut (ihA sigma) (ihB sigma)

end Lucifer.Nominal.Constraints
