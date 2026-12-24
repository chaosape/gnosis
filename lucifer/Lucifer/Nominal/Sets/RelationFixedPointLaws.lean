import Lucifer.Nominal.Sets.RelationFixedPoint

namespace Lucifer.Nominal.Sets.ResourceAction
variable {M : ResourceModel} (R : ResourceAction M) (X : Space.{0})

theorem relationBelowRefl (p : (R.relations X).Carrier) : R.RelationBelow X p p := fun _ _ h => h

theorem relationBelowTrans {p q t : (R.relations X).Carrier}
    (h : R.RelationBelow X p q) (k : R.RelationBelow X q t) : R.RelationBelow X p t := fun x r hx => k x r (h x r hx)

theorem relationBelowAntisymm {p q : (R.relations X).Carrier}
    (h : R.RelationBelow X p q) (k : R.RelationBelow X q p) : p = q := by
  apply Map.ext
  funext x
  apply Assertion.ext R
  funext r
  exact propext (.intro (h x r) (k x r))

theorem relationLeastMonotone (F H : Map (R.relations X) (R.relations X))
    (mh : R.RelationMonotone X H) (below : forall p, R.RelationBelow X (F.toFun p) (H.toFun p)) :
    R.RelationBelow X (R.relationLeast X F) (R.relationLeast X H) := by
  apply R.relationLeastInduction X F
  intro x r h
  exact R.relationLeastFold X H mh x r (below _ x r h)

end Lucifer.Nominal.Sets.ResourceAction
