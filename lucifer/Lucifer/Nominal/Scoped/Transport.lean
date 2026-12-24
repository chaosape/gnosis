import Lucifer.Nominal.Scoped.Derivation

namespace Lucifer.Nominal.Scoped
open FirstOrder
variable {N : List Ty}

/-- A raw substitution is admissible precisely when it has a syntactic
    history-map witness. This is not an assumption of semantic validity. -/
def Admissible {G H} (g : History N G) (h : History N H) (sigma : Substitution G H) : Prop :=
  Exists fun m : History.Map g h => m.terms = sigma

namespace Admissible

theorem ofMap {G H} {g : History N G} {h : History N H} (m : History.Map g h) :
    Admissible g h m.terms := .intro m rfl

theorem identity {G} (g : History N G) : Admissible g g (identitySubstitution G) :=
  ofMap (.id g)

theorem ordinary {G} (g : History N G) (s : Ty) :
    Admissible g (.ordinary s g) (weakeningSubstitution s) := ofMap (.dropOrdinary s g)

theorem fresh {G} (g : History N G) (s : Ty) (allowed : List.Mem s N) :
    Admissible g (.fresh s allowed g) (weakeningSubstitution s) := ofMap (.dropFresh s allowed g)

theorem instantiate {G s} (g : History N G) (t : Term G s) :
    Admissible (.ordinary s g) g (instantiateSubstitution s t) :=
  .intro (History.instantiate g t) (History.instantiateTerms g t)

theorem compose {G H K} {g : History N G} {h : History N H} {k : History N K}
    {sigma : Substitution G H} {tau : Substitution H K}
    (p : Admissible g h sigma) (q : Admissible h k tau) :
    Admissible g k (composeSubstitution sigma tau) := by
  let .intro m hm := p
  let .intro n hn := q
  subst sigma
  subst tau
  exact ofMap (.comp m n)

theorem liftOrdinary {G H} {g : History N G} {h : History N H}
    {sigma : Substitution G H} (p : Admissible g h sigma) (s : Ty) :
    Admissible (.ordinary s g) (.ordinary s h) (liftSubstitution s sigma) := by
  let .intro m hm := p
  subst sigma
  exact ofMap (.liftOrdinary s m)

theorem liftFresh {G H} {g : History N G} {h : History N H}
    {sigma : Substitution G H} (p : Admissible g h sigma) (s : Ty) (allowed : List.Mem s N) :
    Admissible (.fresh s allowed g) (.fresh s allowed h) (liftSubstitution s sigma) := by
  let .intro m hm := p
  subst sigma
  exact ofMap (.liftFresh s allowed m)

end Admissible

theorem substituteWith {G H m} {g : History N G} {h : History N H}
    {Gamma : Context N G} {C : Formula N G} (proof : Derives m g Gamma C)
    (sigma : Substitution G H) (legal : Admissible g h sigma) :
    Derives m h (substituteContext sigma Gamma) (substituteFormula sigma C) := by
  let .intro map hm := legal
  subst sigma
  exact substituteDerivation proof map

theorem instantiateExLeftPremise {G : List Ty} {hist : History N G} {s : Ty} {Gamma : Context N G}
    {A : Formula N (s :: G)} (term : Term G s) {C : Formula N G}
    (premise : Derives .free (.ordinary s hist)
      (instantiate s (freshTerm s) (weakenFormula s A) :: weakenContext s Gamma)
      (weakenFormula s C)) :
    Derives .free hist (instantiate s term A :: Gamma) C := by
  have h := substituteWith premise (instantiateSubstitution s term) (Admissible.instantiate hist term)
  change Derives .free hist
    (substituteFormula (instantiateSubstitution s term)
        (instantiate s (freshTerm s) (weakenFormula s A)) ::
      substituteContext (instantiateSubstitution s term) (weakenContext s Gamma))
    (substituteFormula (instantiateSubstitution s term) (weakenFormula s C)) at h
  rw [substituteFreshExistentialBody, instantiateWeakenContext, instantiateWeakenFormula] at h
  exact h

def CutsBelow (N : List Ty) (bound : Nat) : Prop :=
  forall {G : List Ty} {hist : History N G} {D : Context N G} {B C : Formula N G} {Gamma : Context N G},
    formulaSize B < bound -> Derives .free hist Gamma B ->
    Derives .free hist (B :: D) C -> Derives .free hist (Gamma ++ D) C

theorem allPrincipalReduction {G : List Ty} {hist : History N G} {D : Context N G} {s : Ty} {Gamma : Context N G}
    {A : Formula N (s :: G)} {C : Formula N G} (term : Term G s)
    (producer : Derives .free (.ordinary s hist) (weakenContext s Gamma) A)
    (consumer : Derives .free hist (instantiate s term A :: D) C)
    (smaller : CutsBelow N (formulaSize (Formula.all s A))) :
    Derives .free hist (Gamma ++ D) C := by
  have instantiated := substituteWith producer (instantiateSubstitution s term) (Admissible.instantiate hist term)
  change Derives .free hist
    (substituteContext (instantiateSubstitution s term) (weakenContext s Gamma))
    (substituteFormula (instantiateSubstitution s term) A) at instantiated
  rw [instantiateWeakenContext] at instantiated
  change Derives .free hist Gamma (instantiate s term A) at instantiated
  exact smaller (instantiateSmallerThanQuantifier s term A) instantiated consumer

theorem exPrincipalReduction {G : List Ty} {hist : History N G} {D : Context N G} {s : Ty} {Gamma : Context N G}
    {A : Formula N (s :: G)} {C : Formula N G} (term : Term G s)
    (producer : Derives .free hist Gamma (instantiate s term A))
    (consumer : Derives .free (.ordinary s hist)
      (instantiate s (freshTerm s) (weakenFormula s A) :: weakenContext s D)
      (weakenFormula s C))
    (smaller : CutsBelow N (formulaSize (Formula.ex s A))) :
    Derives .free hist (Gamma ++ D) C := by
  exact smaller (instantiateSmallerThanExistential s term A) producer
    (instantiateExLeftPremise term consumer)

/-- An unused local name is discharged by the checked generic block-left
    rule. No fresh declaration is replaced by an ordinary value. -/
theorem restrictScope {G : List Ty} {hist : History N G} (s : Ty) (allowed : List.Mem s N)
    {Gamma : Context N G} {C : Formula N G} {m : Mode}
    (proof : Derives m (.fresh s allowed hist) (weakenContext s Gamma) (weakenFormula s C)) :
    Derives m hist Gamma C := .blockL (bodies := []) proof

end Lucifer.Nominal.Scoped
