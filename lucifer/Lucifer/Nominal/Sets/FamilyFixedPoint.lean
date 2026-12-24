import Lucifer.Nominal.Sets.FiniteSum
import Lucifer.Nominal.Sets.RelationFixedPoint

namespace Lucifer.Nominal.Sets.ResourceAction
variable {M : ResourceModel} (R : ResourceAction M) {n : Nat} (X : Fin n -> Space.{0})

abbrev families : Space := Space.finiteProduct n (fun i => R.relations (X i))

def FamilyBelow (P Q : (R.families X).Carrier) : Prop :=
  forall i, R.RelationBelow (X i) (P i) (Q i)

def FamilyMonotone (F : Map (R.families X) (R.families X)) : Prop :=
  forall P Q, R.FamilyBelow X P Q -> R.FamilyBelow X (F.toFun P) (F.toFun Q)

def FamilyPreFixed (F : Map (R.families X) (R.families X)) (P : (R.families X).Carrier) : Prop :=
  R.FamilyBelow X (F.toFun P) P

/-- Packing changes only the argument domain, not the resource or its action. -/
def packFamily : Map (R.families X) (R.relations (Space.finiteSum n X)) where
  toFun := Map.cases
  finite := .intro [] (functionSupport.mpr (by
    intro p _ v
    apply Map.ext
    funext x
    cases x
    rfl))

def unpackFamily : Map (R.relations (Space.finiteSum n X)) (R.families X) where
  toFun := fun p i => p.compose (Map.inject X i)
  finite := .intro [] (functionSupport.mpr (by
    intro p _ v
    funext i
    apply Map.ext
    rfl))

theorem unpackPack (p : (R.families X).Carrier) :
    (R.unpackFamily X).toFun ((R.packFamily X).toFun p) = p := by
  funext i
  exact Map.casesInject p i

theorem packUnpack (p : (R.relations (Space.finiteSum n X)).Carrier) :
    (R.packFamily X).toFun ((R.unpackFamily X).toFun p) = p := Map.casesEta p

theorem packBelow {p q : (R.families X).Carrier} (h : R.FamilyBelow X p q) :
    R.RelationBelow (Space.finiteSum n X) ((R.packFamily X).toFun p) ((R.packFamily X).toFun q) :=
  fun x r hr => h x.1 x.2 r hr

theorem unpackBelow {p q : (R.relations (Space.finiteSum n X)).Carrier}
    (h : R.RelationBelow (Space.finiteSum n X) p q) :
    R.FamilyBelow X ((R.unpackFamily X).toFun p) ((R.unpackFamily X).toFun q) :=
  fun i x r hr => h (.mk i x) r hr

def familyOperator (F : Map (R.families X) (R.families X)) :
    Map (R.relations (Space.finiteSum n X)) (R.relations (Space.finiteSum n X)) :=
  (R.packFamily X).compose (F.compose (R.unpackFamily X))

theorem familyOperatorMonotone (F : Map (R.families X) (R.families X)) (mono : R.FamilyMonotone X F) :
    R.RelationMonotone (Space.finiteSum n X) (R.familyOperator X F) :=
  fun _ _ h => R.packBelow X (mono _ _ (R.unpackBelow X h))

def familyLeast (F : Map (R.families X) (R.families X)) : (R.families X).Carrier :=
  (R.unpackFamily X).toFun (R.relationLeast (Space.finiteSum n X) (R.familyOperator X F))

theorem familyLeastInduction (F : Map (R.families X) (R.families X)) {p : (R.families X).Carrier}
    (closed : R.FamilyPreFixed X F p) : R.FamilyBelow X (R.familyLeast X F) p := by
  have prefixed : R.RelationPreFixed (Space.finiteSum n X) (R.familyOperator X F) ((R.packFamily X).toFun p) := by
    change R.RelationBelow _ ((R.packFamily X).toFun (F.toFun ((R.unpackFamily X).toFun ((R.packFamily X).toFun p)))) _
    rw [R.unpackPack]
    exact R.packBelow X closed
  have result := R.unpackBelow X (R.relationLeastInduction _ _ prefixed)
  rw [R.unpackPack] at result
  exact result

theorem familyLeastFixed (F : Map (R.families X) (R.families X)) (mono : R.FamilyMonotone X F) :
    F.toFun (R.familyLeast X F) = R.familyLeast X F := by
  have eq := congrArg (R.unpackFamily X).toFun
    (R.relationLeastFixed _ (R.familyOperator X F) (R.familyOperatorMonotone X F mono))
  change (R.unpackFamily X).toFun ((R.packFamily X).toFun (F.toFun (R.familyLeast X F))) = _ at eq
  rw [R.unpackPack] at eq
  exact eq

theorem familyLeastFold (F : Map (R.families X) (R.families X)) (mono : R.FamilyMonotone X F) :
    R.FamilyPreFixed X F (R.familyLeast X F) := by
  unfold FamilyPreFixed
  rw [R.familyLeastFixed X F mono]
  exact fun _ _ _ h => h

theorem familyLeastUnfold (F : Map (R.families X) (R.families X)) (mono : R.FamilyMonotone X F) :
    R.FamilyBelow X (R.familyLeast X F) (F.toFun (R.familyLeast X F)) := by
  rw [R.familyLeastFixed X F mono]
  exact fun _ _ _ h => h

theorem familyLeastMonotone (F H : Map (R.families X) (R.families X))
    (mh : R.FamilyMonotone X H) (below : forall p, R.FamilyBelow X (F.toFun p) (H.toFun p)) :
    R.FamilyBelow X (R.familyLeast X F) (R.familyLeast X H) := by
  apply R.familyLeastInduction X F
  intro i x r h
  exact R.familyLeastFold X H mh i x r (below _ i x r h)

theorem familyOperatorRename (F : Map (R.families X) (R.families X)) (p : Permutation) :
    R.familyOperator X (Map.rename p F) = Map.rename p (R.familyOperator X F) := by
  apply Map.ext
  funext q
  apply Map.ext
  funext x
  cases x
  rfl

theorem unpackFamilyRename (q : (R.relations (Space.finiteSum n X)).Carrier) (p : Permutation) :
    (R.unpackFamily X).toFun ((R.relations _).action.act p q) =
      (R.families X).action.act p ((R.unpackFamily X).toFun q) := by
  funext i
  apply Map.ext
  rfl

theorem familyLeastRename (F : Map (R.families X) (R.families X)) (p : Permutation) :
    R.familyLeast X (Map.rename p F) = (R.families X).action.act p (R.familyLeast X F) := by
  unfold familyLeast
  rw [R.familyOperatorRename, R.relationLeastRename, R.unpackFamilyRename]

/-- Simultaneous least fixed points are an equivariant supported operation. -/
def familyLeastOperation : Map ((R.families X).arrow (R.families X)) (R.families X) where
  toFun := R.familyLeast X
  finite := .intro [] (functionSupport.mpr (fun p _ F => R.familyLeastRename X F p))

end Lucifer.Nominal.Sets.ResourceAction
