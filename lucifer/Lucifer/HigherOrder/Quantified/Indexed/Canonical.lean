import Lucifer.HigherOrder.Quantified.Indexed.Model
import Lucifer.HigherOrder.Quantified.Indexed.Fiber

namespace Lucifer.HigherOrder.Quantified.Indexed.Canonical

variable {S : Signature} {p : Ty S.arity}

private theorem openAtVariable {G} (s : Ty S.arity) (A : Formula S p (s :: G)) :
    instantiate s (Term.var .here) (substituteFormula (liftSubstitution s (weakeningSubstitution s)) A) = A := by
  unfold instantiate
  rw [substituteFormulaComposition]
  have eq : (composeSubstitution (liftSubstitution s (weakeningSubstitution s))
      (instantiateSubstitution s (Term.var .here)) : Substitution S (s :: G) (s :: G)) =
      (identitySubstitution (s :: G) : Substitution S (s :: G) (s :: G)) := by
    funext A v
    cases v <;> rfl
  rw [eq, substituteFormulaIdentity]

private theorem allCounit {G} (s : Ty S.arity) (A : Formula S p (s :: G)) :
    Entails (weakenFormula s (.all s A)) A := by
  change Provable [.all s (substituteFormula (liftSubstitution s (weakeningSubstitution s)) A)] A
  apply Derives.allL (t := Term.var .here)
  rw [openAtVariable]
  exact .id

private theorem exUnit {G} (s : Ty S.arity) (A : Formula S p (s :: G)) :
    Entails A (weakenFormula s (.ex s A)) := by
  change Provable [A] (.ex s (substituteFormula (liftSubstitution s (weakeningSubstitution s)) A))
  apply Derives.exR (t := Term.var .here)
  rw [openAtVariable]
  exact .id

theorem allOnRepresentatives {G} (s : Ty S.arity) (A : Formula S p G) (B : Formula S p (s :: G)) :
    Entails (weakenFormula s A) B <-> Entails A (.all s B) := by
  constructor
  . exact fun h => .allR h
  . intro h
    exact compose (substituteDerivation h (weakeningSubstitution s)) (allCounit s B)

theorem exOnRepresentatives {G} (s : Ty S.arity) (A : Formula S p (s :: G)) (B : Formula S p G) :
    Entails (.ex s A) B <-> Entails A (weakenFormula s B) := by
  constructor
  . intro h
    exact compose (exUnit s A) (substituteDerivation h (weakeningSubstitution s))
  . intro h
    apply Derives.exL
    exact h

private def descend {G H} (f : Formula S p G -> Formula S p H)
    (mono : forall {a b}, Entails a b -> Entails (f a) (f b)) (x : Value S p G) : Value S p H :=
  Quotient.liftOn x (fun a => denote (f a)) (fun _ _ h => Quotient.sound (.intro (mono h.1) (mono h.2)))

def reindex {G H} (f : Substitution S G H) : Hom (fiber S p G) (fiber S p H) where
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

def universal {G} (s : Ty S.arity) : Value S p (s :: G) -> Value S p G :=
  descend (.all s) (fun {a _} h => (allOnRepresentatives s _ _).mp (compose (allCounit s a) h))

def existential {G} (s : Ty S.arity) : Value S p (s :: G) -> Value S p G :=
  descend (.ex s) (fun {_ b} h => (exOnRepresentatives s _ _).mpr (compose h (exUnit s b)))

def doctrine : Doctrine S p where
  fiber := fiber S p
  reindex := reindex
  identity G x := Quotient.inductionOn x (fun A => congrArg denote (substituteFormulaIdentity A))
  compose f g x := Quotient.inductionOn x (fun A => congrArg denote (substituteFormulaComposition f g A))
  conversion f g h x := Quotient.inductionOn x
    (fun A => congrArg denote (substituteFormulaCongruence A f g h))
  atom a := denote (.atom a)
  atomMap := fun _ _ => rfl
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

end Lucifer.HigherOrder.Quantified.Indexed.Canonical
