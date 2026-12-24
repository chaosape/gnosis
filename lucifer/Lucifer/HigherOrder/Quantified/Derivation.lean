import Lucifer.HigherOrder.Quantified.Substitution

namespace Lucifer.HigherOrder.Quantified

variable {S : Signature} {p : Ty S.arity}

inductive Derives (m : Lucifer.Mode) : {G : List (Ty S.arity)} -> Context S p G -> Formula S p G -> Prop where
  | id {G : List (Ty S.arity)} {A : Formula S p G} : Derives m [A] A
  | exchange {G : List (Ty S.arity)} {Gamma Delta : Context S p G} {C : Formula S p G} :
      Gamma.Perm Delta -> Derives m Gamma C -> Derives m Delta C
  | oneR {G : List (Ty S.arity)} : Derives m (G := G) ([] : Context S p G) Formula.one
  | oneL {G : List (Ty S.arity)} {Gamma : Context S p G} {C : Formula S p G} :
      Derives m Gamma C -> Derives m (Formula.one :: Gamma) C
  | tensorR {G : List (Ty S.arity)} {Gamma Delta : Context S p G} {A B : Formula S p G} :
      Derives m Gamma A -> Derives m Delta B -> Derives m (Gamma ++ Delta) (Formula.tensor A B)
  | tensorL {G : List (Ty S.arity)} {Gamma : Context S p G} {A B C : Formula S p G} :
      Derives m (A :: B :: Gamma) C -> Derives m (Formula.tensor A B :: Gamma) C
  | lolliR {G : List (Ty S.arity)} {Gamma : Context S p G} {A B : Formula S p G} :
      Derives m (A :: Gamma) B -> Derives m Gamma (Formula.lolli A B)
  | lolliL {G : List (Ty S.arity)} {Gamma Delta : Context S p G} {A B C : Formula S p G} :
      Derives m Gamma A -> Derives m (B :: Delta) C ->
      Derives m (Formula.lolli A B :: Gamma ++ Delta) C
  | withR {G : List (Ty S.arity)} {Gamma : Context S p G} {A B : Formula S p G} :
      Derives m Gamma A -> Derives m Gamma B -> Derives m Gamma (Formula.conj A B)
  | withL1 {G : List (Ty S.arity)} {Gamma : Context S p G} {A B C : Formula S p G} :
      Derives m (A :: Gamma) C -> Derives m (Formula.conj A B :: Gamma) C
  | withL2 {G : List (Ty S.arity)} {Gamma : Context S p G} {A B C : Formula S p G} :
      Derives m (B :: Gamma) C -> Derives m (Formula.conj A B :: Gamma) C
  | plusR1 {G : List (Ty S.arity)} {Gamma : Context S p G} {A B : Formula S p G} :
      Derives m Gamma A -> Derives m Gamma (Formula.plus A B)
  | plusR2 {G : List (Ty S.arity)} {Gamma : Context S p G} {A B : Formula S p G} :
      Derives m Gamma B -> Derives m Gamma (Formula.plus A B)
  | plusL {G : List (Ty S.arity)} {Gamma : Context S p G} {A B C : Formula S p G} :
      Derives m (A :: Gamma) C -> Derives m (B :: Gamma) C ->
      Derives m (Formula.plus A B :: Gamma) C
  | topR {G : List (Ty S.arity)} {Gamma : Context S p G} : Derives m Gamma Formula.top
  | zeroL {G : List (Ty S.arity)} {Gamma : Context S p G} {C : Formula S p G} :
      Derives m (Formula.zero :: Gamma) C
  | promote {G : List (Ty S.arity)} {Gamma : Context S p G} {A : Formula S p G} :
      Reusable Gamma -> Derives m Gamma A -> Derives m Gamma (Formula.bang A)
  | derelict {G : List (Ty S.arity)} {Gamma : Context S p G} {A C : Formula S p G} :
      Derives m (A :: Gamma) C -> Derives m (Formula.bang A :: Gamma) C
  | weaken {G : List (Ty S.arity)} {Gamma : Context S p G} {A C : Formula S p G} :
      Derives m Gamma C -> Derives m (Formula.bang A :: Gamma) C
  | contract {G : List (Ty S.arity)} {Gamma : Context S p G} {A C : Formula S p G} :
      Derives m (Formula.bang A :: Formula.bang A :: Gamma) C ->
      Derives m (Formula.bang A :: Gamma) C
  | allR {G : List (Ty S.arity)} {Gamma : Context S p G} {s : Ty S.arity} {A : Formula S p (s :: G)} :
      Derives m (weakenContext s Gamma) A -> Derives m Gamma (Formula.all s A)
  | allL {G : List (Ty S.arity)} {Gamma : Context S p G} {s : Ty S.arity} {A : Formula S p (s :: G)}
      {t : Term S G s} {C : Formula S p G} :
      Derives m (instantiate s t A :: Gamma) C -> Derives m (Formula.all s A :: Gamma) C
  | exR {G : List (Ty S.arity)} {Gamma : Context S p G} {s : Ty S.arity} {A : Formula S p (s :: G)} {t : Term S G s} :
      Derives m Gamma (instantiate s t A) -> Derives m Gamma (Formula.ex s A)
  | exL {G : List (Ty S.arity)} {Gamma : Context S p G} {s : Ty S.arity} {A : Formula S p (s :: G)} {C : Formula S p G} :
      Derives m (A ::
        weakenContext s Gamma) (weakenFormula s C) -> Derives m (Formula.ex s A :: Gamma) C
  | cut {G : List (Ty S.arity)} {Gamma Delta : Context S p G} {A C : Formula S p G} :
      m = .full -> Derives m Gamma A -> Derives m (A :: Delta) C -> Derives m (Gamma ++ Delta) C

abbrev Provable {G : List (Ty S.arity)} := Derives (S := S) (p := p) .full (G := G)
abbrev CutFree {G : List (Ty S.arity)} := Derives (S := S) (p := p) .free (G := G)

/-- A proof without cut is accepted in either mode. -/
theorem Derives.ofCutFree {G : List (Ty S.arity)} {D : Context S p G} {A : Formula S p G}
    (p : CutFree D A) (m : Lucifer.Mode) : Derives m D A := by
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

def substituteContext {G H : List (Ty S.arity)} (sigma : Substitution S G H) (Gamma : Context S p G) :
    Context S p H := Gamma.map (substituteFormula sigma)

theorem reusableSubstitute {G H : List (Ty S.arity)} (sigma : Substitution S G H)
    {Gamma : Context S p G} (reusable : Reusable Gamma) :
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

@[simp] theorem substituteWeakeningContext {G H : List (Ty S.arity)} (sigma : Substitution S G H)
    (s : Ty S.arity) (Gamma : Context S p G) :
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

theorem instantiateWeakenContext {G : List (Ty S.arity)} (s : Ty S.arity) (term : Term S G s)
    (Gamma : Context S p G) :
    substituteContext (instantiateSubstitution s term) (weakenContext s Gamma) = Gamma := by
  induction Gamma with
  | nil => rfl
  | cons A Gamma ih =>
    simp only [weakenContext, substituteContext, List.map_cons]
    rw [instantiateWeakenFormula]
    exact congrArg (List.cons A) ih

theorem substituteDerivation {G : List (Ty S.arity)} {m : Lucifer.Mode} {Gamma : Context S p G}
    {C : Formula S p G} (derivation : Derives m Gamma C) :
    forall {H : List (Ty S.arity)} (sigma : Substitution S G H),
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
      (substituteFormula (liftSubstitution _ sigma) _ ::
        substituteContext (liftSubstitution _ sigma) (weakenContext _ _))
      (substituteFormula (liftSubstitution _ sigma) (weakenFormula _ _)) at h
    rw [substituteWeakeningContext, substituteWeakeningCommutes] at h
    exact Derives.exL h
  | cut hcut _ _ ihA ihB =>
    intro H sigma
    simpa [substituteContext] using Derives.cut hcut (ihA sigma) (ihB sigma)

theorem instantiateExLeftPremise {G : List (Ty S.arity)} {s : Ty S.arity} {Gamma : Context S p G}
    {A : Formula S p (s :: G)} (term : Term S G s) {C : Formula S p G}
    (premise : Derives .free
      (A :: weakenContext s Gamma)
      (weakenFormula s C)) :
    Derives .free (instantiate s term A :: Gamma) C := by
  have h := substituteDerivation premise (instantiateSubstitution s term)
  change Derives .free
    (substituteFormula (instantiateSubstitution s term)
        (A) ::
      substituteContext (instantiateSubstitution s term) (weakenContext s Gamma))
    (substituteFormula (instantiateSubstitution s term) (weakenFormula s C)) at h
  rw [instantiateWeakenContext, instantiateWeakenFormula] at h
  exact h

def CutsBelow (bound : Nat) : Prop :=
  forall {G : List (Ty S.arity)} {D : Context S p G} {B C : Formula S p G} {Gamma : Context S p G},
    formulaSize B < bound -> Derives .free Gamma B ->
    Derives .free (B :: D) C -> Derives .free (Gamma ++ D) C

theorem allPrincipalReduction {G : List (Ty S.arity)} {D : Context S p G} {s : Ty S.arity} {Gamma : Context S p G}
    {A : Formula S p (s :: G)} {C : Formula S p G} (term : Term S G s)
    (producer : Derives .free (weakenContext s Gamma) A)
    (consumer : Derives .free (instantiate s term A :: D) C)
    (smaller : CutsBelow (S := S) (p := p) (formulaSize (Formula.all s A))) :
    Derives .free (Gamma ++ D) C := by
  have instantiated := substituteDerivation producer (instantiateSubstitution s term)
  change Derives .free
    (substituteContext (instantiateSubstitution s term) (weakenContext s Gamma))
    (substituteFormula (instantiateSubstitution s term) A) at instantiated
  rw [instantiateWeakenContext] at instantiated
  change Derives .free Gamma (instantiate s term A) at instantiated
  exact smaller (instantiateSmallerThanQuantifier s term A) instantiated consumer

theorem exPrincipalReduction {G : List (Ty S.arity)} {D : Context S p G} {s : Ty S.arity} {Gamma : Context S p G}
    {A : Formula S p (s :: G)} {C : Formula S p G} (term : Term S G s)
    (producer : Derives .free Gamma (instantiate s term A))
    (consumer : Derives .free
      (A :: weakenContext s D)
      (weakenFormula s C))
    (smaller : CutsBelow (S := S) (p := p) (formulaSize (Formula.ex s A))) :
    Derives .free (Gamma ++ D) C := by
  exact smaller (instantiateSmallerThanExistential s term A) producer
    (instantiateExLeftPremise term consumer)

end Lucifer.HigherOrder.Quantified
