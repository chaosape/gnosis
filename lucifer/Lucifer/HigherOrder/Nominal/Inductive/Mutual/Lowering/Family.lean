import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Syntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering
open Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Check every typed slot, including distinct slots with equal arities. -/
def allSlots {A : Type} : {p : List A} -> ({K : A} -> Slot p K -> Bool) -> Bool
  | [], _ => true
  | _ :: _, f => f .here && allSlots (fun i => f (.there i))

theorem allSlotsTrue {A : Type} {p : List A} (f : {K : A} -> Slot p K -> Bool) :
    allSlots f = true <-> forall {K} (i : Slot p K), f i = true := by
  induction p with
  | nil => exact .intro (fun _ _ i => nomatch i) (fun _ => rfl)
  | cons K p ih =>
    rw [allSlots, Bool.and_eq_true_iff, ih]
    constructor
    . intro h J i
      cases i with
      | here => exact h.1
      | there j => exact h.2 j
    . intro h
      exact .intro (h .here) (fun j => h (.there j))

def checkFamily (f : Kernel.Predicate.Family.System S N P) : Bool := allSlots (fun i => accepted (f.body i))

theorem checkFamilyTrue (f : Kernel.Predicate.Family.System S N P) :
    checkFamily f = true <-> forall {K} (i : Slot P K), accepted (f.body i) = true := allSlotsTrue _

def lowerFamily (f : Kernel.Predicate.Family.System S N P) (h : checkFamily f = true) : Family S N P :=
  fun i => lower (f.body i) ((checkFamilyTrue f).mp h i)

def compileFamily (f : Kernel.Predicate.Family.System S N P) : Option (Family S N P) :=
  if h : checkFamily f = true then some (lowerFamily f h) else none

theorem lowerFamilyFill (f : Kernel.Predicate.Family.System S N P) (h : checkFamily f = true)
    (rho : Assignment S N P) {K} (i : Slot P K) :
    (lowerFamily f h i).fill rho = Template.instantiate rho (f.body i) := lowerFill _ _ rho

theorem compileFamilySome (f : Kernel.Predicate.Family.System S N P) (b : Family S N P) :
    compileFamily f = some (@b) <-> exists h : checkFamily f = true, @Eq (Family S N P) (lowerFamily f h) b := by
  unfold compileFamily
  split <;> simp_all

theorem compileFamilyNone (f : Kernel.Predicate.Family.System S N P) :
    compileFamily f = none <-> checkFamily f = false := by
  unfold compileFamily
  split <;> simp_all

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering
