import Lucifer.Nominal.Sets.Connectives

namespace Lucifer.Nominal.Sets.ResourceAction
variable {M : ResourceModel} (R : ResourceAction M)

/-- Resource inclusion preserves the resource itself. -/
def Below (P Q : R.Assertion) : Prop := forall r, P.predicate.toFun r -> Q.predicate.toFun r

def Monotone (F : Map R.assertions R.assertions) : Prop :=
  forall P Q, R.Below P Q -> R.Below (F.toFun P) (F.toFun Q)

def PreFixed (F : Map R.assertions R.assertions) (P : R.Assertion) : Prop := R.Below (F.toFun P) P

private theorem inverseFixes {p : Permutation} {E : List Name} (h : p.Fixes E) : p.inverse.Fixes E := by
  intro n mem
  change p.unapply n = n
  exact (congrArg p.unapply (h n mem).symm).trans (p.leftInv n)

/-- Renaming a pre-fixed assertion is permitted when it fixes the operator's
    parameters. Neither names nor linear resources are renamed separately. -/
theorem preFixedRename (F : Map R.assertions R.assertions) {E : List Name}
    (support : (functionAction R.assertions R.assertions).Supports E F.toFun)
    (p : Permutation) (fixed : p.Fixes E) {P : R.Assertion} (closed : R.PreFixed F P) :
    R.PreFixed F (R.assertions.action.act p P) := by
  intro r input
  rw [functionSupport.mp support p fixed P] at input
  exact closed (R.action.act p.inverse r) input

/-- Intersect all supported pre-fixed assertions. The family need not share
    a support: closure under permutations fixing F supplies support for its
    intersection. This construction introduces no object-logic rule. -/
def leastPreFixed (F : Map R.assertions R.assertions) : R.Assertion where
  predicate := {
    toFun := fun r => forall P : R.Assertion, R.PreFixed F P -> P.predicate.toFun r
    finite := by
      let .intro E support := F.finite
      refine .intro E (functionSupport.mpr ?_)
      intro p fixed r
      apply propext
      constructor
      . intro h P closed
        have result := h (R.assertions.action.act p P) (R.preFixedRename F support p fixed closed)
        change P.predicate.toFun (R.action.act p.inverse (R.action.act p r)) at result
        simpa only [R.action.cancelLeft] using result
      . intro h P closed
        have result := h (R.assertions.action.act p.inverse P)
          (R.preFixedRename F support p.inverse (inverseFixes fixed) closed)
        change P.predicate.toFun (R.action.act p.inverse.inverse r) at result
        simpa only [Permutation.inverseInverse] using result }
  stable := by
    intro x y r join discard input P closed
    exact P.stable join discard (input P closed)

theorem leastPreFixedLeast (F : Map R.assertions R.assertions) {P : R.Assertion}
    (closed : R.PreFixed F P) : R.Below (R.leastPreFixed F) P := fun _ h => h P closed

/-- Positive introduction: unfolding a monotone definition is contained
    in its least interpretation. -/
theorem leastPreFixedFold (F : Map R.assertions R.assertions) (mono : R.Monotone F) :
    R.PreFixed F (R.leastPreFixed F) := by
  intro r h P closed
  exact closed r (mono _ _ (R.leastPreFixedLeast F closed) r h)

/-- Negative elimination follows from leastness, not from an assumed
    fixed-point equation. -/
theorem leastPreFixedUnfold (F : Map R.assertions R.assertions) (mono : R.Monotone F) :
    R.Below (R.leastPreFixed F) (F.toFun (R.leastPreFixed F)) :=
  R.leastPreFixedLeast F (mono _ _ (R.leastPreFixedFold F mono))

theorem leastPreFixedFixed (F : Map R.assertions R.assertions) (mono : R.Monotone F) :
    F.toFun (R.leastPreFixed F) = R.leastPreFixed F := by
  apply Assertion.ext R
  funext r
  exact propext (.intro (R.leastPreFixedFold F mono r) (R.leastPreFixedUnfold F mono r))

theorem leastPreFixedMonotone (F K : Map R.assertions R.assertions)
    (mk : R.Monotone K) (below : forall P, R.Below (F.toFun P) (K.toFun P)) :
    R.Below (R.leastPreFixed F) (R.leastPreFixed K) := by
  apply R.leastPreFixedLeast F
  intro r h
  exact R.leastPreFixedFold K mk r (below _ r h)

theorem preFixedConjugate (F : Map R.assertions R.assertions) (p : Permutation)
    {P : R.Assertion} (closed : R.PreFixed F P) :
    R.PreFixed (Map.rename p F) (R.assertions.action.act p P) := by
  intro r input
  change (F.toFun (R.assertions.action.act p.inverse (R.assertions.action.act p P))).predicate.toFun
    (R.action.act p.inverse r) at input
  rw [R.assertions.action.cancelLeft] at input
  exact closed _ input

/-- Least interpretations move with their parameters and resources. -/
theorem leastPreFixedRename (F : Map R.assertions R.assertions) (p : Permutation) :
    R.leastPreFixed (Map.rename p F) = R.assertions.action.act p (R.leastPreFixed F) := by
  apply Assertion.ext R
  funext r
  apply propext
  constructor
  . intro h P closed
    exact h (R.assertions.action.act p P) (R.preFixedConjugate F p closed)
  . intro h Q closed
    have back : R.PreFixed F (R.assertions.action.act p.inverse Q) := by
      have c := R.preFixedConjugate (Map.rename p F) p.inverse closed
      have cancel : Map.rename p.inverse (Map.rename p F) = F :=
        (R.assertions.arrow R.assertions).action.cancelLeft p F
      rw [cancel] at c
      exact c
    have result := h (R.assertions.action.act p.inverse Q) back
    change Q.predicate.toFun (R.action.act p.inverse.inverse (R.action.act p.inverse r)) at result
    simpa only [Permutation.inverseInverse, R.action.cancelRight] using result

/-- Taking least pre-fixed points is itself a supported, equivariant
    operation. It can therefore be composed with parameterized operators. -/
def leastOperation : Map (R.assertions.arrow R.assertions) R.assertions where
  toFun := R.leastPreFixed
  finite := .intro [] (functionSupport.mpr (fun p _ F => R.leastPreFixedRename F p))

end Lucifer.Nominal.Sets.ResourceAction
