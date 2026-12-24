import Lucifer.Nominal.Sets.RelationFixedPointLaws

namespace Lucifer.Nominal.Sets.ResourceAction
variable {M : ResourceModel} (R : ResourceAction M) (X Y : Space.{0})

abbrev binaryRelations : Space := (R.relations X).product (R.relations Y)

def BinaryBelow (p q : (R.binaryRelations X Y).Carrier) : Prop :=
  R.RelationBelow X p.1 q.1 /\ R.RelationBelow Y p.2 q.2

def BinaryMonotone {Z : Space.{0}} (F : Map (R.binaryRelations X Y) (R.relations Z)) : Prop :=
  forall p q, R.BinaryBelow X Y p q -> R.RelationBelow Z (F.toFun p) (F.toFun q)

/-- The inner solution retains the outer predicate as a supported parameter. -/
def bekicInner (G : Map (R.binaryRelations X Y) (R.relations Y)) : Map (R.relations X) (R.relations Y) :=
  (R.relationLeastOperation Y).compose (Map.curry G)

def bekicOuter (F : Map (R.binaryRelations X Y) (R.relations X))
    (G : Map (R.binaryRelations X Y) (R.relations Y)) : Map (R.relations X) (R.relations X) :=
  F.compose ((Map.identity _).pair (R.bekicInner X Y G))

def bekicPair (F : Map (R.binaryRelations X Y) (R.relations X))
    (G : Map (R.binaryRelations X Y) (R.relations Y)) : (R.binaryRelations X Y).Carrier :=
  let p := R.relationLeast X (R.bekicOuter X Y F G)
  (p, (R.bekicInner X Y G).toFun p)

theorem bekicSliceMonotone (G : Map (R.binaryRelations X Y) (R.relations Y))
    (mono : R.BinaryMonotone X Y G) (p : (R.relations X).Carrier) :
    R.RelationMonotone Y ((Map.curry G).toFun p) :=
  fun q t h => mono (p,q) (p,t) (.intro (R.relationBelowRefl X p) h)

theorem bekicInnerMonotone (G : Map (R.binaryRelations X Y) (R.relations Y))
    (mono : R.BinaryMonotone X Y G) {p q : (R.relations X).Carrier} (h : R.RelationBelow X p q) :
    R.RelationBelow Y ((R.bekicInner X Y G).toFun p) ((R.bekicInner X Y G).toFun q) :=
  R.relationLeastMonotone Y _ _ (R.bekicSliceMonotone X Y G mono q)
    (fun t => mono (p,t) (q,t) (.intro h (R.relationBelowRefl Y t)))

theorem bekicOuterMonotone (F : Map (R.binaryRelations X Y) (R.relations X))
    (G : Map (R.binaryRelations X Y) (R.relations Y))
    (mf : R.BinaryMonotone X Y F) (mg : R.BinaryMonotone X Y G) :
    R.RelationMonotone X (R.bekicOuter X Y F G) :=
  fun p q h => mf (p,_) (q,_) (.intro h (R.bekicInnerMonotone X Y G mg h))

theorem bekicFixed (F : Map (R.binaryRelations X Y) (R.relations X))
    (G : Map (R.binaryRelations X Y) (R.relations Y))
    (mf : R.BinaryMonotone X Y F) (mg : R.BinaryMonotone X Y G) :
    F.toFun (R.bekicPair X Y F G) = (R.bekicPair X Y F G).1 /\
    G.toFun (R.bekicPair X Y F G) = (R.bekicPair X Y F G).2 :=
  .intro (R.relationLeastFixed X _ (R.bekicOuterMonotone X Y F G mf mg))
    (R.relationLeastFixed Y _ (R.bekicSliceMonotone X Y G mg _))

/-- Simultaneous induction follows from two leastness arguments, not from a
    finite unfolding bound. Both coordinates may have different argument types. -/
theorem bekicInduction (F : Map (R.binaryRelations X Y) (R.relations X))
    (G : Map (R.binaryRelations X Y) (R.relations Y))
    (mf : R.BinaryMonotone X Y F) (mg : R.BinaryMonotone X Y G)
    (p : (R.relations X).Carrier) (q : (R.relations Y).Carrier)
    (fp : R.RelationBelow X (F.toFun (p,q)) p) (gq : R.RelationBelow Y (G.toFun (p,q)) q) :
    R.BinaryBelow X Y (R.bekicPair X Y F G) (p,q) := by
  have inner : R.RelationBelow Y ((R.bekicInner X Y G).toFun p) q := R.relationLeastInduction Y _ gq
  have outer : R.RelationBelow X (R.relationLeast X (R.bekicOuter X Y F G)) p := by
    apply R.relationLeastInduction
    exact R.relationBelowTrans X (mf (p,_) (p,q) (.intro (R.relationBelowRefl X p) inner)) fp
  exact .intro outer (R.relationBelowTrans Y (R.bekicInnerMonotone X Y G mg outer) inner)

theorem bekicBelowAntisymm {p q : (R.binaryRelations X Y).Carrier}
    (h : R.BinaryBelow X Y p q) (k : R.BinaryBelow X Y q p) : p = q :=
  Prod.ext (R.relationBelowAntisymm X h.left k.left) (R.relationBelowAntisymm Y h.right k.right)

end Lucifer.Nominal.Sets.ResourceAction
