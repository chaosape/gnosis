import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.CheckedRules
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.CheckedSemantics
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Examples
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Checked

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.CheckExamples
open Inductive.Kernel.Predicate (Slot)
open Inductive.Mutual.Nested (Slots.left)
open Lucifer.HigherOrder.Quantified (identitySubstitution)
open Induction.Examples (noArgs)
variable {S : Signature} {N : List (Ty S.arity)} {P G K}

/-- A bound predicate is inactive; the recursive predicate is shifted once. -/
def quantifiedBody : Operator S N P G [] :=
  .allPred [] (.lolli (.pred .here noArgs) (.pred (.there .here) noArgs))

theorem quantifiedAccepted : checkPositive (quantifiedBody (S := S) (N := N) (P := P) (G := G)) = true := rfl

def negativeQuantifiedBody : Operator S N P G [] :=
  .exPred [] (.lolli (.pred (.there .here) noArgs) (.pred .here noArgs))

theorem negativeQuantifiedRejected : checkPositive (negativeQuantifiedBody (S := S) (N := N) (P := P) (G := G)) = false := rfl

theorem negativeQuantifiedNoCertificate : Not (Positive (negativeQuantifiedBody (S := S) (N := N) (P := P) (G := G))) :=
  (checkVarianceRejected _ _ _).mp negativeQuantifiedRejected

/-- Non-strict local self-recursion with nested object predicate binders. -/
def localBody : Operator S N P G [] :=
  .plus (.fixed .one) (.lolli (.lolli (.exPred [] (.tensor (.pred .here noArgs) (.pred (.there .here) noArgs)))
    (.fixed .one)) (.fixed .one))

theorem localAccepted : checkPositive (localBody (S := S) (N := N) (P := P) (G := G)) = true := rfl

theorem localFold (h : History S N P G) :
    CutFree h [(fill localBody (least localBody)).openArguments noArgs] (leastAt localBody noArgs) :=
  ((checkPositiveExact localBody).mp localAccepted).constructor h noArgs

/-- Captured target predicates are unrestricted, including negative uses. -/
def captured (i : Slot P []) : Operator S N P G [] :=
  .lolli (.pred (.there i) noArgs) (.pred .here noArgs)

theorem capturedAccepted (i : Slot P []) : checkPositive (captured (S := S) (N := N) (G := G) i) = true := rfl

def familyBody : Family.Bodies S N [[]] P G :=
  Replacement.cons (.allPred [] (.lolli (.lolli (.pred (.there .here) noArgs) (.pred .here noArgs)) (.pred .here noArgs)))
    (fun {J} (i : Slot [] J) => nomatch i)

theorem familyAccepted : (Family.compile (familyBody (S := S) (N := N) (P := P) (G := G))).isSome = true := rfl

def badFamily : Family.Bodies S N [[],[]] P G :=
  Replacement.cons (.fixed .one) (Replacement.cons (.allPred [] (.lolli (.pred (.there (.there .here)) noArgs) (.pred .here noArgs)))
    (fun {J} (i : Slot [] J) => nomatch i))

theorem badLaterEquationRejected : Family.compile (badFamily (S := S) (N := N) (P := P) (G := G)) = none := rfl

theorem badLaterEquationNoCertificate : Not (Family.Positive (badFamily (S := S) (N := N) (P := P) (G := G))) :=
  (Family.compileNone _).mp badLaterEquationRejected

theorem oldSourceAccepted (f : Inductive.Kernel.Predicate.Family.System S N P) :
    (Family.compile (Source.bodies (P := []) (G := G) f.body)).isSome = true := by
  rw [Family.compileSuccess]
  exact (Family.checkExact _).mpr (Source.bodiesPositive _ (Source.systemAccepted f))

theorem checkedBodyCut (h : History S N P G) : CutFree h [Family.leastAt familyBody .here noArgs]
    (Family.leastAt familyBody .here noArgs) := by
  have positive : Family.Positive (familyBody (S := S) (N := N) (P := P) (G := G)) := (Family.checkExact _).mp rfl
  exact cutAdmissible (Family.Positive.unfold positive h .here noArgs) (Family.Positive.constructor positive h .here noArgs)

theorem sourceRoutesAgree (e : Source.Equations S N P) :
    Family.compile (Source.bodies (P := []) (G := G) e) = Source.compile e := Source.familyCompileAgreement e

theorem nonStrictTowerRoutes (n : Nat) :
    Family.compile (Source.bodies (P := P) (G := G) (Source.Examples.towerFamily (S := S) (N := N) (K := K) n)) =
      some (Source.result (Source.Examples.towerFamily n) : Replacement S N [K] P G) := by
  rw [Source.familyCompileAgreement]
  exact (Source.compileSome _ _).mpr (.intro (Source.Examples.towerAccepted n) rfl)

def allBinders (s : Ty S.arity) (allowed : List.Mem s N) : Operator S N P G [] :=
  .all s (.ex s (.nabla s allowed (.allPred [] (.exPred []
    (.lolli (.pred .here noArgs) (.pred (.there (.there .here)) noArgs))))))

theorem allBindersAccepted (s : Ty S.arity) (allowed : List.Mem s N) :
    checkPositive (allBinders (P := P) (G := G) s allowed) = true := rfl

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.CheckExamples
