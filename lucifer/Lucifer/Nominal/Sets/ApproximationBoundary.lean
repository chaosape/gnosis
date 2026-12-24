import Lucifer.Nominal.Sets.RelationFixedPoint
import Lucifer.Countermodels

namespace Lucifer.Nominal.Sets.ApproximationBoundary

/-- Natural-number stages plus one limit point. No nominal names or
    unsupported functions are needed for this counterexample. -/
abbrev indices : Space := Space.trivial (Option Nat)
abbrev resources : ResourceAction Lucifer.tokens.toPartial.asResource := ResourceAction.trivial _
abbrev relations : Space := resources.relations indices

def family {X : Type} (f : X -> resources.Assertion) : Map (Space.trivial X) resources.assertions where
  toFun := f
  finite := .intro [] (functionSupport.mpr (fun _ _ x => by
    apply ResourceAction.Assertion.ext resources
    funext r
    rfl))

private def limit (P : relations.Carrier) : resources.Assertion where
  predicate := {
    toFun := fun r => forall n, (P.toFun (.some n)).predicate.toFun r
    finite := .intro [] (functionSupport.mpr (fun _ _ _ => rfl)) }
  stable := fun join discard h n => (P.toFun (.some n)).stable join discard (h n)

def step (P : relations.Carrier) : relations.Carrier := family (fun i => match i with
  | .some 0 => resources.one
  | .some (n + 1) => P.toFun (.some n)
  | .none => limit P)

/-- Successors require their predecessor. The limit point requires all
    finite points at the same resource, an ordinary universal condition. -/
def operator : Map relations relations where
  toFun := step
  finite := by
    refine .intro [] (functionSupport.mpr ?_)
    intro p _ P
    have unchanged : relations.action.act p P = P := by
      apply Map.ext
      funext x
      apply ResourceAction.Assertion.ext resources
      funext r
      rfl
    rw [unchanged]
    apply Map.ext
    funext x
    apply ResourceAction.Assertion.ext resources
    funext r
    rfl

theorem monotone : resources.RelationMonotone indices operator := by
  intro P Q below x r h
  cases x with
  | none => exact fun n => below (.some n) r (h n)
  | some n =>
    cases n with
    | zero => exact h
    | succ n => exact below (.some n) r h

def approximation : Nat -> relations.Carrier
  | 0 => family (fun _ => resources.zero)
  | n + 1 => operator.toFun (approximation n)

theorem finitePoint (n k : Nat) :
    ((approximation n).toFun (.some k)).predicate.toFun (0 : Nat) <-> k < n := by
  induction n generalizing k with
  | zero => exact .intro False.elim (fun h => (Nat.not_lt_zero k h).elim)
  | succ n ih =>
    cases k with
    | zero => exact .intro (fun _ => Nat.zero_lt_succ n) (fun _ => rfl)
    | succ k => exact (ih k).trans (Nat.succ_lt_succ_iff.symm)

theorem noFiniteLimit (n : Nat) : Not (((approximation n).toFun .none).predicate.toFun (0 : Nat)) := by
  cases n with
  | zero => exact False.elim
  | succ n =>
    intro all
    exact Nat.lt_irrefl n ((finitePoint n n).mp (all n))

abbrev least := resources.relationLeast indices operator

theorem leastFinitePoint (n : Nat) : (least.toFun (.some n)).predicate.toFun (0 : Nat) := by
  induction n with
  | zero => exact resources.relationLeastFold indices operator monotone (.some 0) (0 : Nat) rfl
  | succ n ih => exact resources.relationLeastFold indices operator monotone (.some (n + 1)) (0 : Nat) ih

theorem leastLimit : (least.toFun .none).predicate.toFun (0 : Nat) :=
  resources.relationLeastFold indices operator monotone .none (0 : Nat) leastFinitePoint

/-- Finite unfolding does not exhaust supported least fixed points. A proof
    that assumes every semantic member has a finite unfolding stage cannot
    handle universal recursive bodies. -/
theorem notFiniteApproximationComplete :
    Not (forall x r, (least.toFun x).predicate.toFun r ->
      Exists fun n => ((approximation n).toFun x).predicate.toFun r) := by
  intro exhaustive
  let .intro n h := exhaustive .none (0 : Nat) leastLimit
  exact noFiniteLimit n h

end Lucifer.Nominal.Sets.ApproximationBoundary
