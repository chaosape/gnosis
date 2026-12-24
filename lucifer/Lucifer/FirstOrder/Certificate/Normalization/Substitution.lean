import Lucifer.FirstOrder.Certificate.Normalization.Proof

namespace Lucifer.FirstOrder.Certificate.Normalization

def substituteDerivation {G : List Ty} {m : Mode} {Gamma : Context G}
    {C : Formula G} (derivation : Proof m Gamma C) :
    forall {H : List Ty} (sigma : Substitution G H),
      Proof m (substituteContext sigma Gamma) (substituteFormula sigma C) :=
  fun {H} sigma => match derivation with
  | .id => by
    exact .id
  | .exchange perm p => by
    let ih := fun {H} (s : Substitution _ H) => substituteDerivation p s
    exact .exchange (perm.map (substituteFormula sigma)) (ih sigma)
  | .oneR => by
    exact .oneR
  | .oneL p => by
    let ih := fun {H} (s : Substitution _ H) => substituteDerivation p s
    simpa [substituteContext, substituteFormula] using Proof.oneL (ih sigma)
  | .tensorR p q => by
    let ihA := fun {H} (s : Substitution _ H) => substituteDerivation p s
    let ihB := fun {H} (s : Substitution _ H) => substituteDerivation q s
    simpa [substituteContext, substituteFormula] using Proof.tensorR (ihA sigma) (ihB sigma)
  | .tensorL p => by
    let ih := fun {H} (s : Substitution _ H) => substituteDerivation p s
    simpa [substituteContext, substituteFormula] using Proof.tensorL (ih sigma)
  | .lolliR p => by
    let ih := fun {H} (s : Substitution _ H) => substituteDerivation p s
    simpa [substituteContext, substituteFormula] using Proof.lolliR (ih sigma)
  | .lolliL p q => by
    let ihA := fun {H} (s : Substitution _ H) => substituteDerivation p s
    let ihB := fun {H} (s : Substitution _ H) => substituteDerivation q s
    simpa [substituteContext, substituteFormula] using Proof.lolliL (ihA sigma) (ihB sigma)
  | .withR p q => by
    let ihA := fun {H} (s : Substitution _ H) => substituteDerivation p s
    let ihB := fun {H} (s : Substitution _ H) => substituteDerivation q s
    simpa [substituteContext, substituteFormula] using Proof.withR (ihA sigma) (ihB sigma)
  | .withL1 p => by
    let ih := fun {H} (s : Substitution _ H) => substituteDerivation p s
    simpa [substituteContext, substituteFormula] using Proof.withL1 (ih sigma)
  | .withL2 p => by
    let ih := fun {H} (s : Substitution _ H) => substituteDerivation p s
    simpa [substituteContext, substituteFormula] using Proof.withL2 (ih sigma)
  | .plusR1 p => by
    let ih := fun {H} (s : Substitution _ H) => substituteDerivation p s
    simpa [substituteContext, substituteFormula] using Proof.plusR1 (ih sigma)
  | .plusR2 p => by
    let ih := fun {H} (s : Substitution _ H) => substituteDerivation p s
    simpa [substituteContext, substituteFormula] using Proof.plusR2 (ih sigma)
  | .plusL p q => by
    let ihA := fun {H} (s : Substitution _ H) => substituteDerivation p s
    let ihB := fun {H} (s : Substitution _ H) => substituteDerivation q s
    simpa [substituteContext, substituteFormula] using Proof.plusL (ihA sigma) (ihB sigma)
  | .topR => by
    exact .topR
  | .zeroL => by
    exact .zeroL
  | .promote reusable p => by
    let ih := fun {H} (s : Substitution _ H) => substituteDerivation p s
    exact .promote (reusableSubstitute sigma reusable) (ih sigma)
  | .derelict p => by
    let ih := fun {H} (s : Substitution _ H) => substituteDerivation p s
    simpa [substituteContext, substituteFormula] using Proof.derelict (ih sigma)
  | .weaken p => by
    let ih := fun {H} (s : Substitution _ H) => substituteDerivation p s
    simpa [substituteContext, substituteFormula] using Proof.weaken (ih sigma)
  | .contract p => by
    let ih := fun {H} (s : Substitution _ H) => substituteDerivation p s
    simpa [substituteContext, substituteFormula] using Proof.contract (ih sigma)
  | .allR p => by
    let ih := fun {H} (s : Substitution _ H) => substituteDerivation p s
    have h := ih (liftSubstitution _ sigma)
    rw [substituteWeakeningContext] at h
    simpa [substituteContext, substituteFormula] using Proof.allR h
  | .allL p => by
    let ih := fun {H} (s : Substitution _ H) => substituteDerivation p s
    exact Proof.allL (by
      simpa [substituteContext, substituteFormula, substituteInstantiate] using ih sigma)
  | .exR p => by
    let ih := fun {H} (s : Substitution _ H) => substituteDerivation p s
    exact Proof.exR (by
      simpa [substituteContext, substituteFormula, substituteInstantiate] using ih sigma)
  | .exL p => by
    let ih := fun {H} (s : Substitution _ H) => substituteDerivation p s
    have h := ih (liftSubstitution _ sigma)
    change Proof m
      (substituteFormula (liftSubstitution _ sigma)
        (instantiate _ (freshTerm _) (weakenFormula _ _)) ::
        substituteContext (liftSubstitution _ sigma) (weakenContext _ _))
      (substituteFormula (liftSubstitution _ sigma) (weakenFormula _ _)) at h
    rw [substituteInstantiate, substituteFreshTerm, substituteWeakeningCommutes,
      substituteWeakeningContext, substituteWeakeningCommutes] at h
    exact Proof.exL h
  | .cut hcut p q => by
    let ihA := fun {H} (s : Substitution _ H) => substituteDerivation p s
    let ihB := fun {H} (s : Substitution _ H) => substituteDerivation q s
    simpa [substituteContext] using Proof.cut hcut (ihA sigma) (ihB sigma)

termination_by structural derivation

def instantiateExLeftPremise {G : List Ty} {s : Ty} {Gamma : Context G}
    {A : Formula (s :: G)} (term : Term G s) {C : Formula G}
    (premise : Proof .free
      (instantiate s (freshTerm s) (weakenFormula s A) :: weakenContext s Gamma)
      (weakenFormula s C)) :
    Proof .free (instantiate s term A :: Gamma) C := by
  have h := substituteDerivation premise (instantiateSubstitution s term)
  change Proof .free
    (substituteFormula (instantiateSubstitution s term)
        (instantiate s (freshTerm s) (weakenFormula s A)) ::
      substituteContext (instantiateSubstitution s term) (weakenContext s Gamma))
    (substituteFormula (instantiateSubstitution s term) (weakenFormula s C)) at h
  rw [substituteFreshExistentialBody, instantiateWeakenContext, instantiateWeakenFormula] at h
  exact h

def CutsBelow (bound : Nat) : Type :=
  forall {G : List Ty} {D : Context G} {B C : Formula G} {Gamma : Context G},
    formulaSize B < bound -> Proof .free Gamma B ->
    Proof .free (B :: D) C -> Proof .free (Gamma ++ D) C

def allPrincipalReduction {G : List Ty} {D : Context G} {s : Ty} {Gamma : Context G}
    {A : Formula (s :: G)} {C : Formula G} (term : Term G s)
    (producer : Proof .free (weakenContext s Gamma) A)
    (consumer : Proof .free (instantiate s term A :: D) C)
    (smaller : CutsBelow (formulaSize (Formula.all s A))) :
    Proof .free (Gamma ++ D) C := by
  have instantiated := substituteDerivation producer (instantiateSubstitution s term)
  change Proof .free
    (substituteContext (instantiateSubstitution s term) (weakenContext s Gamma))
    (substituteFormula (instantiateSubstitution s term) A) at instantiated
  rw [instantiateWeakenContext] at instantiated
  change Proof .free Gamma (instantiate s term A) at instantiated
  exact smaller (instantiateSmallerThanQuantifier s term A) instantiated consumer

def exPrincipalReduction {G : List Ty} {D : Context G} {s : Ty} {Gamma : Context G}
    {A : Formula (s :: G)} {C : Formula G} (term : Term G s)
    (producer : Proof .free Gamma (instantiate s term A))
    (consumer : Proof .free
      (instantiate s (freshTerm s) (weakenFormula s A) :: weakenContext s D)
      (weakenFormula s C))
    (smaller : CutsBelow (formulaSize (Formula.ex s A))) :
    Proof .free (Gamma ++ D) C := by
  exact smaller (instantiateSmallerThanExistential s term A) producer
    (instantiateExLeftPremise term consumer)

end Lucifer.FirstOrder.Certificate.Normalization
