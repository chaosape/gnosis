import Lucifer.Nominal.Equational.Derivation

namespace Lucifer.Nominal.Equational
open FirstOrder Scoped
variable {N : List Ty}

/-- A raw substitution is admissible precisely when it has a syntactic
    history-map witness. This is not an assumption of semantic validity. -/
def Admissible {G H} (g : World N G) (h : World N H) (sigma : Substitution G H) : Prop :=
  Exists fun m : World.Map g h => m.terms = sigma

namespace Admissible

theorem ofMap {G H} {g : World N G} {h : World N H} (m : World.Map g h) :
    Admissible g h m.terms := .intro m rfl

theorem identity {G} (g : World N G) : Admissible g g (identitySubstitution G) :=
  ofMap (.id g)

theorem ordinary {G} (g : World N G) (s : Ty) :
    Admissible g (.ordinary s g) (weakeningSubstitution s) := ofMap (.dropOrdinary s g)

theorem fresh {G} (g : World N G) (s : Ty) (allowed : List.Mem s N) :
    Admissible g (.fresh s allowed g) (weakeningSubstitution s) := ofMap (.dropFresh s allowed g)

theorem instantiate {G s} (g : World N G) (t : Term G s) :
    Admissible (.ordinary s g) g (instantiateSubstitution s t) :=
  .intro (World.instantiate g t) (World.instantiateTerms g t)

theorem compose {G H K} {g : World N G} {h : World N H} {k : World N K}
    {sigma : Substitution G H} {tau : Substitution H K}
    (p : Admissible g h sigma) (q : Admissible h k tau) :
    Admissible g k (composeSubstitution sigma tau) := by
  let .intro m hm := p
  let .intro n hn := q
  subst sigma
  subst tau
  exact ofMap (.comp m n)

theorem liftOrdinary {G H} {g : World N G} {h : World N H}
    {sigma : Substitution G H} (p : Admissible g h sigma) (s : Ty) :
    Admissible (.ordinary s g) (.ordinary s h) (liftSubstitution s sigma) := by
  let .intro m hm := p
  subst sigma
  exact ofMap (.liftOrdinary s m)

theorem liftFresh {G H} {g : World N G} {h : World N H}
    {sigma : Substitution G H} (p : Admissible g h sigma) (s : Ty) (allowed : List.Mem s N) :
    Admissible (.fresh s allowed g) (.fresh s allowed h) (liftSubstitution s sigma) := by
  let .intro m hm := p
  subst sigma
  exact ofMap (.liftFresh s allowed m)

end Admissible

theorem substituteWith {G H m} {g : World N G} {h : World N H}
    {Gamma : Scoped.Context N G} {C : Scoped.Formula N G} (proof : Derives m g Gamma C)
    (sigma : Substitution G H) (legal : Admissible g h sigma) :
    Derives m h (substituteContext sigma Gamma) (Scoped.substituteFormula sigma C) := by
  let .intro map hm := legal
  subst sigma
  exact substituteDerivation proof map

theorem instantiateExLeftPremise {G : List Ty} {hist : World N G} {s : Ty} {Gamma : Scoped.Context N G}
    {A : Scoped.Formula N (s :: G)} (term : Term G s) {C : Scoped.Formula N G}
    (premise : Derives .free (.ordinary s hist)
      (Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s A) :: Scoped.weakenContext s Gamma)
      (Scoped.weakenFormula s C)) :
    Derives .free hist (Scoped.instantiate s term A :: Gamma) C := by
  have h := substituteWith premise (instantiateSubstitution s term) (Admissible.instantiate hist term)
  change Derives .free hist
    (Scoped.substituteFormula (instantiateSubstitution s term)
        (Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s A)) ::
      substituteContext (instantiateSubstitution s term) (Scoped.weakenContext s Gamma))
    (Scoped.substituteFormula (instantiateSubstitution s term) (Scoped.weakenFormula s C)) at h
  rw [substituteFreshExistentialBody, instantiateWeakenContext, Scoped.instantiateWeakenFormula] at h
  exact h

def CutsBelow (N : List Ty) (bound : Nat) : Prop :=
  forall {G : List Ty} {hist : World N G} {D : Scoped.Context N G} {B C : Scoped.Formula N G} {Gamma : Scoped.Context N G},
    Scoped.formulaSize B < bound -> Derives .free hist Gamma B ->
    Derives .free hist (B :: D) C -> Derives .free hist (Gamma ++ D) C

theorem allPrincipalReduction {G : List Ty} {hist : World N G} {D : Scoped.Context N G} {s : Ty} {Gamma : Scoped.Context N G}
    {A : Scoped.Formula N (s :: G)} {C : Scoped.Formula N G} (term : Term G s)
    (producer : Derives .free (.ordinary s hist) (Scoped.weakenContext s Gamma) A)
    (consumer : Derives .free hist (Scoped.instantiate s term A :: D) C)
    (smaller : CutsBelow N (Scoped.formulaSize (Scoped.Formula.all s A))) :
    Derives .free hist (Gamma ++ D) C := by
  have instantiated := substituteWith producer (instantiateSubstitution s term) (Admissible.instantiate hist term)
  change Derives .free hist
    (substituteContext (instantiateSubstitution s term) (Scoped.weakenContext s Gamma))
    (Scoped.substituteFormula (instantiateSubstitution s term) A) at instantiated
  rw [instantiateWeakenContext] at instantiated
  change Derives .free hist Gamma (Scoped.instantiate s term A) at instantiated
  exact smaller (Scoped.instantiateSmallerThanQuantifier s term A) instantiated consumer

theorem exPrincipalReduction {G : List Ty} {hist : World N G} {D : Scoped.Context N G} {s : Ty} {Gamma : Scoped.Context N G}
    {A : Scoped.Formula N (s :: G)} {C : Scoped.Formula N G} (term : Term G s)
    (producer : Derives .free hist Gamma (Scoped.instantiate s term A))
    (consumer : Derives .free (.ordinary s hist)
      (Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s A) :: Scoped.weakenContext s D)
      (Scoped.weakenFormula s C))
    (smaller : CutsBelow N (Scoped.formulaSize (Scoped.Formula.ex s A))) :
    Derives .free hist (Gamma ++ D) C := by
  exact smaller (Scoped.instantiateSmallerThanExistential s term A) producer
    (instantiateExLeftPremise term consumer)

/-- An unused local name is discharged by the checked generic block-left
    rule. No fresh declaration is replaced by an ordinary value. -/
theorem restrictScope {G : List Ty} {hist : World N G} (s : Ty) (allowed : List.Mem s N)
    {Gamma : Scoped.Context N G} {C : Scoped.Formula N G} {m : Mode}
    (proof : Derives m (.fresh s allowed hist) (Scoped.weakenContext s Gamma) (Scoped.weakenFormula s C)) :
    Derives m hist Gamma C := .blockL (bodies := []) proof

theorem assumeDerivation {G m} {hist : World N G} {Gamma : Scoped.Context N G} {C : Scoped.Formula N G}
    (d : Derives m hist Gamma C) (f : Constraints.Theory.Fact N G) : Derives m (hist.assume f) Gamma C := by
  have result := substituteDerivation d (World.Map.addFact hist f)
  simpa only [World.Map.terms, World.Map.addFact, Scoped.History.Map.terms,
    substituteContext,
    show Scoped.substituteFormula (identitySubstitution G) = id from funext Scoped.substituteFormulaIdentity,
    List.map_id, id_eq] using result

theorem dischargeDerivation {G m} {hist : World N G} {Gamma : Scoped.Context N G} {C : Scoped.Formula N G}
    {f : Constraints.Theory.Fact N G} (d : Derives m (hist.assume f) Gamma C) (e : hist.Proves f) :
    Derives m hist Gamma C := by
  have result := substituteDerivation d (World.Map.discharge hist f e)
  simpa only [World.Map.terms, World.Map.discharge, Scoped.History.Map.terms,
    substituteContext,
    show Scoped.substituteFormula (identitySubstitution G) = id from funext Scoped.substituteFormulaIdentity,
    List.map_id, id_eq] using result

theorem Admissible.assume {G H} {g : World N G} {h : World N H} {sigma : Substitution G H}
    (legal : Admissible g h sigma) (f : Constraints.Theory.Fact N H) : Admissible g (h.assume f) sigma := by
  let .intro map eq := legal
  exact .intro (map.assumeTarget f) eq

end Lucifer.Nominal.Equational
