import Lucifer.HigherOrder.Nominal.Equational.Derivation

namespace Lucifer.HigherOrder.Nominal.Equational
open Scoped
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution
  weakeningSubstitution instantiateSubstitution substitute substituteByWeakening)
variable {S : Signature} {N : List (Ty S.arity)}

/-- A raw substitution is admissible precisely when it has a syntactic
    history-map witness. This is not an assumption of semantic validity. -/
def Admissible {G H} (g : World S N G) (h : World S N H) (sigma : Substitution S G H) : Prop :=
  Exists fun m : World.Map g h => @Eq (Substitution S G H) (@World.Map.terms S N G H g h m) (@sigma)

namespace Admissible

theorem ofMap {G H} {g : World S N G} {h : World S N H} (m : World.Map g h) :
    Admissible g h m.terms := .intro m rfl

theorem identity {G} (g : World S N G) : Admissible g g (identitySubstitution G) :=
  ofMap (.id g)

theorem ordinary {G} (g : World S N G) (s : (Ty S.arity)) :
    Admissible g (.ordinary s g) (weakeningSubstitution s) := ofMap (.dropOrdinary s g)

theorem fresh {G} (g : World S N G) (s : (Ty S.arity)) (allowed : List.Mem s N) :
    Admissible g (.fresh s allowed g) (weakeningSubstitution s) := ofMap (.dropFresh s allowed g)

theorem instantiate {G s} (g : World S N G) (t : Term S G s) :
    Admissible (.ordinary s g) g (instantiateSubstitution s t) :=
  .intro (World.instantiate g t) (World.instantiateTerms g t)

theorem compose {G H K} {g : World S N G} {h : World S N H} {k : World S N K}
    {sigma : Substitution S G H} {tau : Substitution S H K}
    (p : Admissible g h sigma) (q : Admissible h k tau) :
    Admissible g k (composeSubstitution sigma tau) := by
  let .intro m hm := p
  let .intro n hn := q
  rw [<- hm, <- hn]
  exact ofMap (.comp m n)

theorem liftOrdinary {G H} {g : World S N G} {h : World S N H}
    {sigma : Substitution S G H} (p : Admissible g h sigma) (s : (Ty S.arity)) :
    Admissible (.ordinary s g) (.ordinary s h) (liftSubstitution s sigma) := by
  let .intro m hm := p
  rw [<- hm]
  exact ofMap (.liftOrdinary s m)

theorem liftFresh {G H} {g : World S N G} {h : World S N H}
    {sigma : Substitution S G H} (p : Admissible g h sigma) (s : (Ty S.arity)) (allowed : List.Mem s N) :
    Admissible (.fresh s allowed g) (.fresh s allowed h) (liftSubstitution s sigma) := by
  let .intro m hm := p
  rw [<- hm]
  exact ofMap (.liftFresh s allowed m)

end Admissible

theorem substituteWith {G H m} {g : World S N G} {h : World S N H}
    {Gamma : Scoped.Context S N G} {C : Scoped.Formula S N G} (proof : Derives m g Gamma C)
    (sigma : Substitution S G H) (legal : Admissible g h sigma) :
    Derives m h (substituteContext sigma Gamma) (Scoped.substituteFormula sigma C) := by
  let .intro map hm := legal
  rw [<- hm]
  exact substituteDerivation proof map

theorem instantiateExLeftPremise {G : List (Ty S.arity)} {hist : World S N G} {s : (Ty S.arity)} {Gamma : Scoped.Context S N G}
    {A : Scoped.Formula S N (s :: G)} (term : Term S G s) {C : Scoped.Formula S N G}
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

def CutsBelow (S : Signature) (N : List (Ty S.arity)) (bound : Nat) : Prop :=
  forall {G : List (Ty S.arity)} {hist : World S N G} {D : Scoped.Context S N G} {B C : Scoped.Formula S N G} {Gamma : Scoped.Context S N G},
    Scoped.formulaSize B < bound -> Derives .free hist Gamma B ->
    Derives .free hist (B :: D) C -> Derives .free hist (Gamma ++ D) C

theorem allPrincipalReduction {G : List (Ty S.arity)} {hist : World S N G} {D : Scoped.Context S N G} {s : (Ty S.arity)} {Gamma : Scoped.Context S N G}
    {A : Scoped.Formula S N (s :: G)} {C : Scoped.Formula S N G} (term : Term S G s)
    (producer : Derives .free (.ordinary s hist) (Scoped.weakenContext s Gamma) A)
    (consumer : Derives .free hist (Scoped.instantiate s term A :: D) C)
    (smaller : CutsBelow S N (Scoped.formulaSize (Scoped.Formula.all s A))) :
    Derives .free hist (Gamma ++ D) C := by
  have instantiated := substituteWith producer (instantiateSubstitution s term) (Admissible.instantiate hist term)
  change Derives .free hist
    (substituteContext (instantiateSubstitution s term) (Scoped.weakenContext s Gamma))
    (Scoped.substituteFormula (instantiateSubstitution s term) A) at instantiated
  rw [instantiateWeakenContext] at instantiated
  change Derives .free hist Gamma (Scoped.instantiate s term A) at instantiated
  exact smaller (Scoped.instantiateSmallerThanQuantifier s term A) instantiated consumer

theorem exPrincipalReduction {G : List (Ty S.arity)} {hist : World S N G} {D : Scoped.Context S N G} {s : (Ty S.arity)} {Gamma : Scoped.Context S N G}
    {A : Scoped.Formula S N (s :: G)} {C : Scoped.Formula S N G} (term : Term S G s)
    (producer : Derives .free hist Gamma (Scoped.instantiate s term A))
    (consumer : Derives .free (.ordinary s hist)
      (Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s A) :: Scoped.weakenContext s D)
      (Scoped.weakenFormula s C))
    (smaller : CutsBelow S N (Scoped.formulaSize (Scoped.Formula.ex s A))) :
    Derives .free hist (Gamma ++ D) C := by
  exact smaller (Scoped.instantiateSmallerThanExistential s term A) producer
    (instantiateExLeftPremise term consumer)

/-- An unused local name is discharged by the checked generic block-left
    rule. No fresh declaration is replaced by an ordinary value. -/
theorem restrictScope {G : List (Ty S.arity)} {hist : World S N G} (s : (Ty S.arity)) (allowed : List.Mem s N)
    {Gamma : Scoped.Context S N G} {C : Scoped.Formula S N G} {m : Mode}
    (proof : Derives m (.fresh s allowed hist) (Scoped.weakenContext s Gamma) (Scoped.weakenFormula s C)) :
    Derives m hist Gamma C := .blockL (bodies := []) proof

theorem assumeDerivation {G m} {hist : World S N G} {Gamma : Scoped.Context S N G} {C : Scoped.Formula S N G}
    (d : Derives m hist Gamma C) (f : Fact S N G) : Derives m (hist.assume f) Gamma C := by
  have result := substituteDerivation d (World.Map.addFact hist f)
  simpa only [World.Map.terms, World.Map.addFact, Scoped.History.Map.terms,
    substituteContext,
    show Scoped.substituteFormula (identitySubstitution G) = id from funext Scoped.substituteFormulaIdentity,
    List.map_id, id_eq] using result

theorem dischargeDerivation {G m} {hist : World S N G} {Gamma : Scoped.Context S N G} {C : Scoped.Formula S N G}
    {f : Fact S N G} (d : Derives m (hist.assume f) Gamma C) (e : hist.Proves f) :
    Derives m hist Gamma C := by
  have result := substituteDerivation d (World.Map.discharge hist f e)
  simpa only [World.Map.terms, World.Map.discharge, Scoped.History.Map.terms,
    substituteContext,
    show Scoped.substituteFormula (identitySubstitution G) = id from funext Scoped.substituteFormulaIdentity,
    List.map_id, id_eq] using result

theorem Admissible.assume {G H} {g : World S N G} {h : World S N H} {sigma : Substitution S G H}
    (legal : Admissible g h sigma) (f : Fact S N H) : Admissible g (h.assume f) sigma := by
  let .intro map eq := legal
  exact .intro (map.assumeTarget f) eq

end Lucifer.HigherOrder.Nominal.Equational
