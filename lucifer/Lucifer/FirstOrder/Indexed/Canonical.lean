import Lucifer.FirstOrder.Indexed.Model
import Lucifer.FirstOrder.Indexed.Fiber

namespace Lucifer.FirstOrder.Indexed.Canonical

private theorem openAtVariable {G} (s : Ty) (A : Formula (s :: G)) :
    instantiate s (freshTerm s) (substituteFormula (liftSubstitution s (weakeningSubstitution s)) A) = A := by
  unfold instantiate
  rw [substituteFormulaComposition]
  have eq : composeSubstitution (liftSubstitution s (weakeningSubstitution s))
      (instantiateSubstitution s (freshTerm s)) = identitySubstitution (s :: G) := by
    funext ty i h
    cases i using Fin.cases with
    | zero =>
      cases h
      change substitute (instantiateSubstitution s (freshTerm s))
        (liftSubstitution s (weakeningSubstitution s) s 0 rfl) = freshTerm s
      rw [liftSubstitutionZero]
      exact instantiateSubstitutionZero s (freshTerm s)
    | succ i =>
      change substitute (instantiateSubstitution s (freshTerm s))
        (weaken s (weakeningSubstitution s ty i h)) = _
      exact instantiateWeakenTerm s _ _
  rw [eq, substituteFormulaIdentity]

private theorem allCounit {G} (s : Ty) (A : Formula (s :: G)) :
    Entails (weakenFormula s (.all s A)) A := by
  change Provable [.all s (substituteFormula (liftSubstitution s (weakeningSubstitution s)) A)] A
  apply Derives.allL (t := freshTerm s)
  rw [openAtVariable]
  exact .id

private theorem exUnit {G} (s : Ty) (A : Formula (s :: G)) :
    Entails A (weakenFormula s (.ex s A)) := by
  change Provable [A] (.ex s (substituteFormula (liftSubstitution s (weakeningSubstitution s)) A))
  apply Derives.exR (t := freshTerm s)
  rw [openAtVariable]
  exact .id

theorem allOnRepresentatives {G} (s : Ty) (A : Formula G) (B : Formula (s :: G)) :
    Entails (weakenFormula s A) B <-> Entails A (.all s B) := by
  constructor
  . exact fun h => .allR h
  . intro h
    exact compose (substituteDerivation h (weakeningSubstitution s)) (allCounit s B)

theorem exOnRepresentatives {G} (s : Ty) (A : Formula (s :: G)) (B : Formula G) :
    Entails (.ex s A) B <-> Entails A (weakenFormula s B) := by
  constructor
  . intro h
    exact compose (exUnit s A) (substituteDerivation h (weakeningSubstitution s))
  . intro h
    apply Derives.exL
    rw [instantiate, instantiateWeakenFormula]
    exact h

private def descend {G H} (f : Formula G -> Formula H)
    (mono : forall {a b}, Entails a b -> Entails (f a) (f b)) (x : Value G) : Value H :=
  Quotient.liftOn x (fun a => denote (f a)) (fun _ _ h => Quotient.sound (.intro (mono h.1) (mono h.2)))

def reindex {G H} (f : Substitution G H) : Hom (fiber G) (fiber H) where
  map := descend (substituteFormula f) (fun h => substituteDerivation h f)
  mono := by
    intro x y
    induction x using Quotient.inductionOn with | _ A =>
      induction y using Quotient.inductionOn with | _ B =>
        exact fun h => substituteDerivation (show Entails A B from h) f
  unit := rfl
  greatest := rfl
  least := rfl
  mul := Lucifer.Quotient.onTwo (fun _ _ => rfl)
  hom := Lucifer.Quotient.onTwo (fun _ _ => rfl)
  meet := Lucifer.Quotient.onTwo (fun _ _ => rfl)
  join := Lucifer.Quotient.onTwo (fun _ _ => rfl)
  box := fun x => Quotient.inductionOn x (fun _ => rfl)

def universal {G} (s : Ty) : Value (s :: G) -> Value G :=
  descend (.all s) (fun {a _} h => (allOnRepresentatives s _ _).mp (compose (allCounit s a) h))

def existential {G} (s : Ty) : Value (s :: G) -> Value G :=
  descend (.ex s) (fun {_ b} h => (exOnRepresentatives s _ _).mpr (compose h (exUnit s b)))

def doctrine : Doctrine where
  fiber := fiber
  reindex := reindex
  identity G x := Quotient.inductionOn x (fun A => congrArg denote (substituteFormulaIdentity A))
  compose f g x := Quotient.inductionOn x (fun A => congrArg denote (substituteFormulaComposition f g A))
  atom p args := denote (.atom p args)
  atomMap := fun _ _ _ => rfl
  all := universal
  ex := existential
  allAdj := by
    intro G s x y
    induction x using Quotient.inductionOn with | _ A =>
      exact Quotient.inductionOn y (fun B => allOnRepresentatives s A B)
  exAdj := by
    intro G s x y
    induction x using Quotient.inductionOn with | _ A =>
      exact Quotient.inductionOn y (fun B => exOnRepresentatives s A B)
  allMap := fun _ _ x => Quotient.inductionOn x (fun _ => rfl)
  exMap := fun _ _ x => Quotient.inductionOn x (fun _ => rfl)

end Lucifer.FirstOrder.Indexed.Canonical
