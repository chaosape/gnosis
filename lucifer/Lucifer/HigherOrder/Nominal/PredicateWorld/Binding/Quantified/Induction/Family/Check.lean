import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Check
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Variance
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Family

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
open Inductive.Kernel.Predicate (Slot)
open Inductive.Mutual.Lowering (allSlots allSlotsTrue)
variable {S : Signature} {N : List (Ty S.arity)} {R P G H K}

/-- Check every component, retaining free predicate and term captures. -/
def check (b : Bodies S N R P G) : Bool :=
  allSlots (fun i => checkVariance (familyMask R P) true (b i))

theorem checkExact (b : Bodies S N R P G) : check b = true <-> Positive b := by
  constructor
  . intro accepted K i
    exact checkVarianceSound _ _ _ ((allSlotsTrue _).mp accepted i)
  . intro positive
    exact (allSlotsTrue _).mpr (fun i => (positive i).checked)

theorem checkSubstitute (b : Bodies S N R P G) (sigma : Substitution S G H) :
    check (substitute b sigma) = check b := by
  unfold check substitute
  have eq : @Eq ({K : List (Ty S.arity)} -> Slot R K -> Bool)
      (fun i => checkVariance (familyMask R P) true ((b i).substitute (underArguments _ sigma)))
      (fun i => checkVariance (familyMask R P) true (b i)) := by
    funext J j
    exact checkVarianceSubstitute _ _ _ _
  rw [eq]

/-- The output is the existing impredicative encoding. Checking rejects
    precisely bodies lacking the syntactic positivity certificate. -/
def compile (b : Bodies S N R P G) : Option (Replacement S N R P G) :=
  if check b then some (least b) else none

theorem compileSome (b : Bodies S N R P G) (a : Replacement S N R P G) :
    compile b = some (@a) <-> Positive b /\ @Eq (Replacement S N R P G) (least b) a := by
  unfold compile
  rw [<- checkExact]
  split <;> simp_all

theorem compileNone (b : Bodies S N R P G) : compile b = none <-> Not (Positive b) := by
  unfold compile
  rw [<- checkExact]
  split <;> simp_all

theorem compileSuccess (b : Bodies S N R P G) : (compile b).isSome = check b := by
  unfold compile
  split <;> simp_all

theorem compilePositive (b : Bodies S N R P G) (positive : Positive b) :
    compile b = some (least b : Replacement S N R P G) := (compileSome b _).mpr (.intro positive rfl)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
