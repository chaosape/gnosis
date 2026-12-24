import Lucifer.HigherOrder.Nominal.Inductive.Positive.Body
import Lucifer.HigherOrder.Nominal.Inductive.Parameters
import Lucifer.HigherOrder.Nominal.Equational.Congruence
import Lucifer.HigherOrder.Nominal.Equational.World
import Lucifer.Derivation

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Equational
open Kernel.Predicate (Slot)
open Scoped (freshTerm PredicateSymbol substituteFreshTerm)
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution
  weakeningSubstitution instantiateSubstitution substitute substituteByWeakening)
variable {S : Signature} {N : List (Ty S.arity)}

def testFormula {G} : Fact S N G -> Formula S N G
  | .equal t u => .equal t u
  | .fresh (s := s) allowed n v => .fresh s allowed n v

theorem testFormulaSubstitution {G H} (sigma : Substitution S G H) (f : Fact S N G) :
    testFormula (f.substitute sigma) = substituteFormula sigma (testFormula f) := by
  cases f <;> rfl

def AtomsEq {G} (w : World S N G) (p : PredicateSymbol S)
    (args args' : (i : Fin p.arity) -> Term S G (p.domain i)) : Prop :=
  forall i, w.Proves (.equal (args i) (args' i))

inductive Derives (m : Mode) : {G : List (Ty S.arity)} -> World S N G -> Context S N G -> Formula S N G -> Prop where
  | id {G : List (Ty S.arity)} {g : World S N G} {A : Formula S N G} : Derives m g [A] A
  | exchange {G : List (Ty S.arity)} {g : World S N G} {Gamma Delta : Context S N G} {C : Formula S N G} :
      Gamma.Perm Delta -> Derives m g Gamma C -> Derives m g Delta C
  | oneR {G : List (Ty S.arity)} {g : World S N G} : Derives m (G := G) g ([] : Context S N G) Formula.one
  | oneL {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {C : Formula S N G} :
      Derives m g Gamma C -> Derives m g (Formula.one :: Gamma) C
  | tensorR {G : List (Ty S.arity)} {g : World S N G} {Gamma Delta : Context S N G} {A B : Formula S N G} :
      Derives m g Gamma A -> Derives m g Delta B -> Derives m g (Gamma ++ Delta) (Formula.tensor A B)
  | tensorL {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {A B C : Formula S N G} :
      Derives m g (A :: B :: Gamma) C -> Derives m g (Formula.tensor A B :: Gamma) C
  | lolliR {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {A B : Formula S N G} :
      Derives m g (A :: Gamma) B -> Derives m g Gamma (Formula.lolli A B)
  | lolliL {G : List (Ty S.arity)} {g : World S N G} {Gamma Delta : Context S N G} {A B C : Formula S N G} :
      Derives m g Gamma A -> Derives m g (B :: Delta) C ->
      Derives m g (Formula.lolli A B :: Gamma ++ Delta) C
  | withR {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {A B : Formula S N G} :
      Derives m g Gamma A -> Derives m g Gamma B -> Derives m g Gamma (Formula.conj A B)
  | withL1 {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {A B C : Formula S N G} :
      Derives m g (A :: Gamma) C -> Derives m g (Formula.conj A B :: Gamma) C
  | withL2 {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {A B C : Formula S N G} :
      Derives m g (B :: Gamma) C -> Derives m g (Formula.conj A B :: Gamma) C
  | plusR1 {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {A B : Formula S N G} :
      Derives m g Gamma A -> Derives m g Gamma (Formula.plus A B)
  | plusR2 {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {A B : Formula S N G} :
      Derives m g Gamma B -> Derives m g Gamma (Formula.plus A B)
  | plusL {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {A B C : Formula S N G} :
      Derives m g (A :: Gamma) C -> Derives m g (B :: Gamma) C ->
      Derives m g (Formula.plus A B :: Gamma) C
  | topR {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} : Derives m g Gamma Formula.top
  | zeroL {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {C : Formula S N G} :
      Derives m g (Formula.zero :: Gamma) C
  | promote {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {A : Formula S N G} :
      Reusable Gamma -> Derives m g Gamma A -> Derives m g Gamma (Formula.bang A)
  | derelict {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {A C : Formula S N G} :
      Derives m g (A :: Gamma) C -> Derives m g (Formula.bang A :: Gamma) C
  | weaken {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {A C : Formula S N G} :
      Derives m g Gamma C -> Derives m g (Formula.bang A :: Gamma) C
  | contract {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {A C : Formula S N G} :
      Derives m g (Formula.bang A :: Formula.bang A :: Gamma) C ->
      Derives m g (Formula.bang A :: Gamma) C
  | allR {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {s : (Ty S.arity)} {A : Formula S N (s :: G)} :
      Derives m (.ordinary s g) (weakenContext s Gamma) A -> Derives m g Gamma (Formula.all s A)
  | allL {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {s : (Ty S.arity)} {A : Formula S N (s :: G)}
      {t : Term S G s} {C : Formula S N G} :
      Derives m g (instantiate s t A :: Gamma) C -> Derives m g (Formula.all s A :: Gamma) C
  | exR {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {s : (Ty S.arity)} {A : Formula S N (s :: G)} {t : Term S G s} :
      Derives m g Gamma (instantiate s t A) -> Derives m g Gamma (Formula.ex s A)
  | exL {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {s : (Ty S.arity)} {A : Formula S N (s :: G)} {C : Formula S N G} :
      Derives m (.ordinary s g) (instantiate s (freshTerm s) (weakenFormula s A) ::
        weakenContext s Gamma) (weakenFormula s C) -> Derives m g (Formula.ex s A :: Gamma) C
  | nablaR {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {s : (Ty S.arity)} {allowed : List.Mem s N}
      {A : Formula S N (s :: G)} :
      Derives m (.fresh s allowed g) (weakenContext s Gamma) A -> Derives m g Gamma (Formula.nabla s allowed A)
  | nablaL {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {s : (Ty S.arity)} {allowed : List.Mem s N}
      {A : Formula S N (s :: G)} {C : Formula S N G} :
      Derives m (.fresh s allowed g) (A :: weakenContext s Gamma) (weakenFormula s C) ->
      Derives m g (Formula.nabla s allowed A :: Gamma) C
  | generic {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {s : (Ty S.arity)} {allowed : List.Mem s N}
      {A B : Formula S N (s :: G)} :
      Derives m (.fresh s allowed g) (A :: weakenContext s Gamma) B ->
      Derives m g (Formula.nabla s allowed A :: Gamma) (Formula.nabla s allowed B)
  | blockR {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {s : (Ty S.arity)} {allowed : List.Mem s N}
      {bodies : Context S N (s :: G)} {B : Formula S N (s :: G)} :
      Derives m (.fresh s allowed g) (bodies ++ weakenContext s Gamma) B ->
      Derives m g (bodies.map (Formula.nabla s allowed) ++ Gamma) (.nabla s allowed B)
  | blockL {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {s : (Ty S.arity)} {allowed : List.Mem s N}
      {bodies : Context S N (s :: G)} {C : Formula S N G} :
      Derives m (.fresh s allowed g) (bodies ++ weakenContext s Gamma) (weakenFormula s C) ->
      Derives m g (bodies.map (Formula.nabla s allowed) ++ Gamma) C
  | freshR {G : List (Ty S.arity)} {g : World S N G} {s t} {allowed : List.Mem s N}
      {n : Term S G s} {value : Term S G t} {Gamma : Context S N G} :
      g.Proves (.fresh allowed n value) -> Derives m g Gamma .one -> Derives m g Gamma (.fresh s allowed n value)
  | equalR {G : List (Ty S.arity)} {g : World S N G} {s} {t u : Term S G s} {Gamma : Context S N G} :
      g.Proves (.equal t u) -> Derives m g Gamma .one -> Derives m g Gamma (.equal t u)
  | freshL {G : List (Ty S.arity)} {g : World S N G} {s t} {allowed : List.Mem s N}
      {n : Term S G s} {value : Term S G t} {Gamma : Context S N G} {C : Formula S N G} :
      Derives m g Gamma C -> Derives m g (.fresh s allowed n value :: Gamma) C
  | equalL {G : List (Ty S.arity)} {g : World S N G} {s} {t u : Term S G s}
      {Gamma : Context S N G} {C : Formula S N G} :
      Derives m g Gamma C -> Derives m g (.equal t u :: Gamma) C
  | atomEq {G : List (Ty S.arity)} {g : World S N G} {p : PredicateSymbol S}
      {args args' : (i : Fin p.arity) -> Term S G (p.domain i)} :
      AtomsEq g p args args' -> Derives m g [.atom p args] (.atom p args')
  | testL {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {C : Formula S N G} (f : Fact S N G) :
      Derives m (g.assume f) Gamma C -> Derives m g (testFormula f :: Gamma) C
  | absurd {G : List (Ty S.arity)} {g : World S N G} {Gamma : Context S N G} {C : Formula S N G} :
      g.Inconsistent -> Derives m g Gamma C
  -- A definition is closed over its formal parameters. The fold premise
  -- consumes exactly the context in the conclusion.
  | muR {P G K} {w : World S N G} {b : Family S N P} {i : Slot P K} {args : Substitution S K G} {Gamma : Context S N G} :
      Derives m w Gamma (substituteFormula args ((b i).fill (definition b))) ->
      Derives m w Gamma (.mu b i args)
  -- Every component has an induction step without ambient linear assumptions,
  -- in its own ordinary formal-parameter world. Equal argument instances are
  -- admitted explicitly, while the selected resource occurrence stays one.
  | muL {P G K} {w : World S N G} {b : Family S N P} {i : Slot P K} {args args' : Substitution S K G}
      {I : Assignment S N P} {Gamma : Context S N G} {C : Formula S N G} :
      (forall {J} (j : Slot P J), Derives m (parameterWorld J) [(b j).fill I] (I j)) -> SubstitutionsEqual w args args' ->
      Derives m w (substituteFormula args' (I i) :: Gamma) C ->
      Derives m w (.mu b i args :: Gamma) C
  | cut {G : List (Ty S.arity)} {g : World S N G} {Gamma Delta : Context S N G} {A C : Formula S N G} :
      m = .full -> Derives m g Gamma A -> Derives m g (A :: Delta) C -> Derives m g (Gamma ++ Delta) C

abbrev Provable {G : List (Ty S.arity)} := Derives (S := S) (N := N) .full (G := G)
abbrev CutFree {G : List (Ty S.arity)} := Derives (S := S) (N := N) .free (G := G)

/-- A proof without cut is accepted in either mode. -/
theorem Derives.ofCutFree {G : List (Ty S.arity)} {g : World S N G} {D : Context S N G} {A : Formula S N G}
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
  | atomEq p => exact .atomEq p
  | testL f _ ih => exact .testL f ih
  | absurd p => exact .absurd p
  | muR _ ih => exact .muR ih
  | muL _ related _ ih jh => exact .muL ih related jh
  | cut eq => cases eq

def substituteContext {G H : List (Ty S.arity)} (sigma : Substitution S G H) (Gamma : Context S N G) :
    Context S N H := Gamma.map (substituteFormula sigma)

theorem reusableSubstitute {G H : List (Ty S.arity)} (sigma : Substitution S G H)
    {Gamma : Context S N G} (reusable : Reusable Gamma) :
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

@[simp] theorem substituteWeakeningCommutes {G H : List (Ty S.arity)} (sigma : Substitution S G H)
    (s : (Ty S.arity)) (A : Formula S N G) :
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
      funext ty i
      exact (substituteByWeakening s (sigma i)).symm
    _ = substituteFormula (weakeningSubstitution s) (substituteFormula sigma A) :=
      (substituteFormulaComposition _ _ A).symm

@[simp] theorem substituteWeakeningContext {G H : List (Ty S.arity)} (sigma : Substitution S G H)
    (s : (Ty S.arity)) (Gamma : Context S N G) :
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

theorem substituteFreshExistentialBody {G : List (Ty S.arity)} (s : (Ty S.arity))
    (term : Term S G s) (body : Formula S N (s :: G)) :
    substituteFormula (instantiateSubstitution s term)
        (instantiate s (freshTerm s) (weakenFormula s body)) = instantiate s term body := by
  rw [substituteInstantiate]
  have hterm : substitute (instantiateSubstitution s term) (freshTerm s) = term := by
    rfl
  rw [hterm, substituteWeakeningCommutes]
  simpa [instantiate] using
    (instantiateWeakenFormula s term (substituteFormula (instantiateSubstitution s term) body))

theorem instantiateWeakenContext {G : List (Ty S.arity)} (s : (Ty S.arity)) (term : Term S G s)
    (Gamma : Context S N G) :
    substituteContext (instantiateSubstitution s term) (weakenContext s Gamma) = Gamma := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    simp only [weakenContext, substituteContext, List.map_cons]
    rw [instantiateWeakenFormula]
    exact congrArg (List.cons A) ih

theorem substituteNablaContext {G H : List (Ty S.arity)} (s : (Ty S.arity)) (allowed : List.Mem s N)
    (sigma : Substitution S G H) (bodies : Context S N (s :: G)) :
    substituteContext sigma (bodies.map (Formula.nabla s allowed)) =
      (substituteContext (liftSubstitution s sigma) bodies).map (Formula.nabla s allowed) := by
  simp only [substituteContext, List.map_map, Function.comp_def, substituteFormula]

theorem substituteDerivation {G : List (Ty S.arity)} {m : Mode} {g : World S N G}
    {Gamma : Context S N G} {C : Formula S N G} (proof : Derives m g Gamma C) :
    forall {H : List (Ty S.arity)} {h : World S N H} (sigma : World.Map g h),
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
    have h := ih (World.Map.liftOrdinary _ sigma)
    simp only [World.Map.liftOrdinaryTerms] at h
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
    have h := ih (World.Map.liftOrdinary _ sigma)
    change Derives m (.ordinary _ htarget)
      (substituteFormula (World.Map.liftOrdinary _ sigma).terms
        (instantiate _ (freshTerm _) (weakenFormula _ _)) ::
        substituteContext (World.Map.liftOrdinary _ sigma).terms (weakenContext _ _))
      (substituteFormula (World.Map.liftOrdinary _ sigma).terms (weakenFormula _ _)) at h
    simp only [World.Map.liftOrdinaryTerms] at h
    rw [substituteInstantiate, substituteFreshTerm, substituteWeakeningCommutes,
      substituteWeakeningContext, substituteWeakeningCommutes] at h
    exact Derives.exL h
  | nablaR _ ih =>
    intro H htarget sigma
    exact .nablaR (by simpa only [World.Map.liftFreshTerms, substituteWeakeningContext] using ih (World.Map.liftFresh _ _ sigma))
  | nablaL _ ih =>
    intro H htarget sigma
    have h := ih (World.Map.liftFresh _ _ sigma)
    change Derives m (.fresh _ _ htarget) (substituteFormula (World.Map.liftFresh _ _ sigma).terms _ ::
      substituteContext (World.Map.liftFresh _ _ sigma).terms (weakenContext _ _))
      (substituteFormula (World.Map.liftFresh _ _ sigma).terms (weakenFormula _ _)) at h
    simp only [World.Map.liftFreshTerms] at h
    rw [substituteWeakeningContext, substituteWeakeningCommutes] at h
    exact .nablaL h
  | generic _ ih =>
    intro H htarget sigma
    have h := ih (World.Map.liftFresh _ _ sigma)
    change Derives m (.fresh _ _ htarget) (substituteFormula (World.Map.liftFresh _ _ sigma).terms _ ::
      substituteContext (World.Map.liftFresh _ _ sigma).terms (weakenContext _ _)) _ at h
    simp only [World.Map.liftFreshTerms] at h
    rw [substituteWeakeningContext] at h
    exact .generic h
  | @blockR G g Gamma s allowed bodies B _ ih =>
    intro H htarget sigma
    have h := ih (World.Map.liftFresh s allowed sigma)
    change Derives m (.fresh s allowed htarget) (substituteContext (World.Map.liftFresh s allowed sigma).terms (bodies ++ weakenContext s Gamma)) _ at h
    simp only [substituteContext, List.map_append] at h
    change Derives m (.fresh s allowed htarget) (substituteContext (World.Map.liftFresh s allowed sigma).terms bodies ++
      substituteContext (World.Map.liftFresh s allowed sigma).terms (weakenContext s Gamma)) _ at h
    simp only [World.Map.liftFreshTerms] at h
    rw [substituteWeakeningContext] at h
    simpa only [substituteContext, List.map_append, List.map_map, Function.comp_def, substituteFormula] using
      (Derives.blockR (allowed := allowed) h)
  | @blockL G g Gamma s allowed bodies C _ ih =>
    intro H htarget sigma
    have h := ih (World.Map.liftFresh s allowed sigma)
    change Derives m (.fresh s allowed htarget) (substituteContext (World.Map.liftFresh s allowed sigma).terms (bodies ++ weakenContext s Gamma))
      (substituteFormula (World.Map.liftFresh s allowed sigma).terms (weakenFormula s C)) at h
    simp only [substituteContext, List.map_append] at h
    change Derives m (.fresh s allowed htarget) (substituteContext (World.Map.liftFresh s allowed sigma).terms bodies ++
      substituteContext (World.Map.liftFresh s allowed sigma).terms (weakenContext s Gamma)) _ at h
    simp only [World.Map.liftFreshTerms] at h
    rw [substituteWeakeningContext, substituteWeakeningCommutes] at h
    simpa only [substituteContext, List.map_append, List.map_map, Function.comp_def, substituteFormula] using
      (Derives.blockL (allowed := allowed) h)
  | freshR evidence _ ih =>
    intro H htarget sigma
    exact .freshR (sigma.transport evidence) (ih sigma)
  | equalR t _ ih =>
    intro H htarget sigma
    exact .equalR (sigma.transport t) (ih sigma)
  | freshL _ ih => intro H htarget sigma; exact .freshL (ih sigma)
  | equalL _ ih => intro H htarget sigma; exact .equalL (ih sigma)
  | atomEq p => intro H htarget sigma; exact .atomEq (fun i => sigma.transport (p i))
  | testL f _ ih =>
    intro H htarget sigma
    have body := ih (sigma.liftAssume f)
    have result := Derives.testL (f.substitute sigma.terms) body
    simpa only [testFormulaSubstitution, World.Map.liftAssumeTerms, substituteContext, List.map_cons] using result
  | absurd p => intro H htarget sigma; exact .absurd (sigma.inconsistent p)
  | muR _ ih =>
    intro H target sigma
    apply Derives.muR
    simpa only [substituteFormulaComposition] using ih sigma
  | muL step related _ _ ih =>
    intro H target sigma
    apply Derives.muL step
    . intro r x
      exact sigma.transport (related x)
    . simpa only [substituteContext, List.map_cons, substituteFormulaComposition] using ih sigma
  | cut hcut _ _ ihA ihB =>
    intro H htarget sigma
    simpa [substituteContext] using Derives.cut hcut (ihA sigma) (ihB sigma)

end Lucifer.HigherOrder.Nominal.Inductive.Positive
