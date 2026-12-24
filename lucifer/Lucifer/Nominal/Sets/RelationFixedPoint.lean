import Lucifer.Nominal.Sets.FixedPoint

namespace Lucifer.Nominal.Sets.ResourceAction
variable {M : ResourceModel} (R : ResourceAction M) (X : Space.{0})

/-- Supported predicates with arguments in X and resource assertions as values. -/
abbrev relations : Space := X.arrow R.assertions

def RelationBelow (P Q : (R.relations X).Carrier) : Prop :=
  forall x r, (P.toFun x).predicate.toFun r -> (Q.toFun x).predicate.toFun r

def RelationMonotone (F : Map (R.relations X) (R.relations X)) : Prop :=
  forall P Q, R.RelationBelow X P Q -> R.RelationBelow X (F.toFun P) (F.toFun Q)

def RelationPreFixed (F : Map (R.relations X) (R.relations X)) (P : (R.relations X).Carrier) : Prop :=
  R.RelationBelow X (F.toFun P) P

private theorem inverseFixes {p : Permutation} {E : List Name} (h : p.Fixes E) : p.inverse.Fixes E := by
  intro n mem
  exact (congrArg p.unapply (h n mem).symm).trans (p.leftInv n)

theorem relationPreFixedRename (F : Map (R.relations X) (R.relations X)) {E : List Name}
    (support : (functionAction (R.relations X) (R.relations X)).Supports E F.toFun)
    (p : Permutation) (fixed : p.Fixes E) {P : (R.relations X).Carrier} (closed : R.RelationPreFixed X F P) :
    R.RelationPreFixed X F ((R.relations X).action.act p P) := by
  intro x r input
  rw [functionSupport.mp support p fixed P] at input
  exact closed (X.action.act p.inverse x) (R.action.act p.inverse r) input

private def relationIntersection (F : Map (R.relations X) (R.relations X)) : Predicate (X.product R.space) where
  toFun := fun xr => forall P, R.RelationPreFixed X F P -> (P.toFun xr.1).predicate.toFun xr.2
  finite := by
    let .intro E support := F.finite
    refine .intro E (functionSupport.mpr ?_)
    intro p fixed xr
    apply propext
    constructor
    . intro h P closed
      have result := h ((R.relations X).action.act p P) (R.relationPreFixedRename X F support p fixed closed)
      change (P.toFun (X.action.act p.inverse (X.action.act p xr.1))).predicate.toFun
        (R.action.act p.inverse (R.action.act p xr.2)) at result
      simpa only [X.action.cancelLeft, R.action.cancelLeft] using result
    . intro h P closed
      have result := h ((R.relations X).action.act p.inverse P)
        (R.relationPreFixedRename X F support p.inverse (inverseFixes fixed) closed)
      change (P.toFun (X.action.act p.inverse.inverse xr.1)).predicate.toFun
        (R.action.act p.inverse.inverse xr.2) at result
      simpa only [Permutation.inverseInverse] using result

/-- The least pre-fixed relation has one finite support for its joint
    argument/resource behavior, not a separate incompatible name choice at
    each argument. -/
def relationLeast (F : Map (R.relations X) (R.relations X)) : (R.relations X).Carrier where
  toFun := fun x => {
    predicate := (Map.curry (R.relationIntersection X F)).toFun x
    stable := fun join discard h P closed => (P.toFun x).stable join discard (h P closed) }
  finite := by
    let .intro E support := (Map.curry (R.relationIntersection X F)).finite
    refine .intro E (functionSupport.mpr ?_)
    intro p fixed x
    apply Assertion.ext R
    exact congrArg Map.toFun (functionSupport.mp support p fixed x)

theorem relationLeastInduction (F : Map (R.relations X) (R.relations X)) {P : (R.relations X).Carrier}
    (closed : R.RelationPreFixed X F P) : R.RelationBelow X (R.relationLeast X F) P := fun _ _ h => h P closed

theorem relationLeastFold (F : Map (R.relations X) (R.relations X)) (mono : R.RelationMonotone X F) :
    R.RelationPreFixed X F (R.relationLeast X F) := by
  intro x r h P closed
  exact closed x r (mono _ _ (R.relationLeastInduction X F closed) x r h)

theorem relationLeastUnfold (F : Map (R.relations X) (R.relations X)) (mono : R.RelationMonotone X F) :
    R.RelationBelow X (R.relationLeast X F) (F.toFun (R.relationLeast X F)) :=
  R.relationLeastInduction X F (mono _ _ (R.relationLeastFold X F mono))

theorem relationLeastFixed (F : Map (R.relations X) (R.relations X)) (mono : R.RelationMonotone X F) :
    F.toFun (R.relationLeast X F) = R.relationLeast X F := by
  apply Map.ext
  funext x
  apply Assertion.ext R
  funext r
  exact propext (.intro (R.relationLeastFold X F mono x r) (R.relationLeastUnfold X F mono x r))

theorem relationPreFixedConjugate (F : Map (R.relations X) (R.relations X)) (p : Permutation)
    {P : (R.relations X).Carrier} (closed : R.RelationPreFixed X F P) :
    R.RelationPreFixed X (Map.rename p F) ((R.relations X).action.act p P) := by
  intro x r input
  change ((F.toFun ((R.relations X).action.act p.inverse ((R.relations X).action.act p P))).toFun
    (X.action.act p.inverse x)).predicate.toFun (R.action.act p.inverse r) at input
  rw [(R.relations X).action.cancelLeft] at input
  exact closed _ _ input

theorem relationLeastRename (F : Map (R.relations X) (R.relations X)) (p : Permutation) :
    R.relationLeast X (Map.rename p F) = (R.relations X).action.act p (R.relationLeast X F) := by
  apply Map.ext
  funext x
  apply Assertion.ext R
  funext r
  apply propext
  constructor
  . intro h P closed
    exact h ((R.relations X).action.act p P) (R.relationPreFixedConjugate X F p closed)
  . intro h Q closed
    have back : R.RelationPreFixed X F ((R.relations X).action.act p.inverse Q) := by
      have c := R.relationPreFixedConjugate X (Map.rename p F) p.inverse closed
      have cancel : Map.rename p.inverse (Map.rename p F) = F :=
        ((R.relations X).arrow (R.relations X)).action.cancelLeft p F
      rw [cancel] at c
      exact c
    have result := h ((R.relations X).action.act p.inverse Q) back
    change (Q.toFun (X.action.act p.inverse.inverse (X.action.act p.inverse x))).predicate.toFun
      (R.action.act p.inverse.inverse (R.action.act p.inverse r)) at result
    simpa only [Permutation.inverseInverse, X.action.cancelRight, R.action.cancelRight] using result

def relationLeastOperation : Map ((R.relations X).arrow (R.relations X)) (R.relations X) where
  toFun := R.relationLeast X
  finite := .intro [] (functionSupport.mpr (fun p _ F => R.relationLeastRename X F p))

end Lucifer.Nominal.Sets.ResourceAction
