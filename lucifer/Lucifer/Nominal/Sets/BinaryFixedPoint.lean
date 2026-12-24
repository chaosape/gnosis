import Lucifer.Nominal.Sets.FamilyFixedPoint
import Lucifer.Nominal.Sets.Bekic

namespace Lucifer.Nominal.Sets.ResourceAction
variable {M : ResourceModel} (R : ResourceAction M) (X Y : Space.{0})

def binaryDomains : Fin 2 -> Space := Fin.cases X (fun _ => Y)

def binaryToFamily : Map (R.binaryRelations X Y) (R.families (binaryDomains X Y)) where
  toFun := fun v i => Fin.cases (motive := fun j => (R.relations (binaryDomains X Y j)).Carrier) v.1 (fun _ => v.2) i
  finite := .intro [] (functionSupport.mpr (by
    intro p _ v
    funext i
    cases i using Fin.cases <;> rfl))

def familyToBinary : Map (R.families (binaryDomains X Y)) (R.binaryRelations X Y) where
  toFun := fun v => (v 0, v 1)
  finite := .intro [] (functionSupport.mpr (fun _ _ _ => rfl))

theorem binaryRoundTrip (v : (R.binaryRelations X Y).Carrier) :
    (R.familyToBinary X Y).toFun ((R.binaryToFamily X Y).toFun v) = v := rfl

theorem binaryFamilyRoundTrip (v : (R.families (binaryDomains X Y)).Carrier) :
    (R.binaryToFamily X Y).toFun ((R.familyToBinary X Y).toFun v) = v := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ k => nomatch k

theorem binaryBelowFamily {p q : (R.binaryRelations X Y).Carrier} (h : R.BinaryBelow X Y p q) :
    R.FamilyBelow (binaryDomains X Y) ((R.binaryToFamily X Y).toFun p) ((R.binaryToFamily X Y).toFun q) := by
  intro i
  cases i using Fin.cases with
  | zero => exact h.left
  | succ j => exact h.right

theorem familyBelowBinary {p q : (R.families (binaryDomains X Y)).Carrier}
    (h : R.FamilyBelow (binaryDomains X Y) p q) :
    R.BinaryBelow X Y ((R.familyToBinary X Y).toFun p) ((R.familyToBinary X Y).toFun q) := .intro (h 0) (h 1)

def binaryOperator (F : Map (R.binaryRelations X Y) (R.relations X))
    (G : Map (R.binaryRelations X Y) (R.relations Y)) :
    Map (R.families (binaryDomains X Y)) (R.families (binaryDomains X Y)) :=
  (R.binaryToFamily X Y).compose ((F.pair G).compose (R.familyToBinary X Y))

theorem binaryOperatorMonotone (F : Map (R.binaryRelations X Y) (R.relations X))
    (G : Map (R.binaryRelations X Y) (R.relations Y))
    (mf : R.BinaryMonotone X Y F) (mg : R.BinaryMonotone X Y G) :
    R.FamilyMonotone (binaryDomains X Y) (R.binaryOperator X Y F G) :=
  fun p q h => R.binaryBelowFamily X Y (.intro
    (mf ((R.familyToBinary X Y).toFun p) ((R.familyToBinary X Y).toFun q) (R.familyBelowBinary X Y h))
    (mg ((R.familyToBinary X Y).toFun p) ((R.familyToBinary X Y).toFun q) (R.familyBelowBinary X Y h)))

def binaryLeast (F : Map (R.binaryRelations X Y) (R.relations X))
    (G : Map (R.binaryRelations X Y) (R.relations Y)) : (R.binaryRelations X Y).Carrier :=
  (R.familyToBinary X Y).toFun (R.familyLeast (binaryDomains X Y) (R.binaryOperator X Y F G))

theorem binaryLeastFixed (F : Map (R.binaryRelations X Y) (R.relations X))
    (G : Map (R.binaryRelations X Y) (R.relations Y))
    (mf : R.BinaryMonotone X Y F) (mg : R.BinaryMonotone X Y G) :
    (F.toFun (R.binaryLeast X Y F G), G.toFun (R.binaryLeast X Y F G)) = R.binaryLeast X Y F G := by
  have eq := congrArg (R.familyToBinary X Y).toFun
    (R.familyLeastFixed (binaryDomains X Y) (R.binaryOperator X Y F G) (R.binaryOperatorMonotone X Y F G mf mg))
  exact eq

theorem binaryLeastInduction (F : Map (R.binaryRelations X Y) (R.relations X))
    (G : Map (R.binaryRelations X Y) (R.relations Y)) (p : (R.binaryRelations X Y).Carrier)
    (h : R.BinaryBelow X Y (F.toFun p, G.toFun p) p) : R.BinaryBelow X Y (R.binaryLeast X Y F G) p := by
  have closed : R.FamilyPreFixed (binaryDomains X Y) (R.binaryOperator X Y F G) ((R.binaryToFamily X Y).toFun p) :=
    R.binaryBelowFamily X Y h
  exact R.familyBelowBinary X Y (R.familyLeastInduction _ _ closed)

/-- Bekic decomposition: the simultaneous least solution equals the nested
    parameterized solutions, with no restriction to finite approximations. -/
theorem bekicDecomposition (F : Map (R.binaryRelations X Y) (R.relations X))
    (G : Map (R.binaryRelations X Y) (R.relations Y))
    (mf : R.BinaryMonotone X Y F) (mg : R.BinaryMonotone X Y G) :
    R.binaryLeast X Y F G = R.bekicPair X Y F G := by
  apply R.bekicBelowAntisymm X Y
  . apply R.binaryLeastInduction
    have eq := R.bekicFixed X Y F G mf mg
    rw [eq.left, eq.right]
    exact .intro (R.relationBelowRefl _ _) (R.relationBelowRefl _ _)
  . apply R.bekicInduction X Y F G mf mg
    . have eq := congrArg Prod.fst (R.binaryLeastFixed X Y F G mf mg)
      exact fun x r h => (congrArg (fun p : (R.relations X).Carrier => (p.toFun x).predicate.toFun r) eq).mp h
    . have eq := congrArg Prod.snd (R.binaryLeastFixed X Y F G mf mg)
      exact fun x r h => (congrArg (fun p : (R.relations Y).Carrier => (p.toFun x).predicate.toFun r) eq).mp h

end Lucifer.Nominal.Sets.ResourceAction
