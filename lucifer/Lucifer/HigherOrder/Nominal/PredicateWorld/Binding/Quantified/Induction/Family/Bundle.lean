import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Binding

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
open Inductive.Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)} {P Q G H R}

/-- Additive packaging shares a closure specification, never its linear input. -/
def bundle (R : List (List (Ty S.arity))) (f : {K : List (Ty S.arity)} -> Slot R K -> Formula S N P G) : Formula S N P G :=
  match R with | [] => .fixed .top | _ :: R => .conj (f .here) (bundle R (fun i => f (.there i)))

theorem bundleSubstitute (R) (f : {K : List (Ty S.arity)} -> Slot R K -> Formula S N P G) (sigma : Substitution S G H) :
    (bundle R f).substitute sigma = bundle R (fun i => (f i).substitute sigma) := by
  induction R with
  | nil => rfl
  | cons K R ih => change Formula.conj _ _ = Formula.conj _ _; rw [ih]

theorem bundleRename (R) (f : {K : List (Ty S.arity)} -> Slot R K -> Formula S N P G) (rho : Renaming P Q) :
    (bundle R f).rename rho = bundle R (fun i => (f i).rename rho) := by
  induction R with
  | nil => rfl
  | cons K R ih => change Formula.conj _ _ = Formula.conj _ _; rw [ih]

theorem bundleReplace (R) (f : {K : List (Ty S.arity)} -> Slot R K -> Formula S N P G) (r : Replacement S N P Q G) :
    (bundle R f).replace r = bundle R (fun i => (f i).replace r) := by
  induction R with
  | nil => rfl
  | cons K R ih => change Formula.conj _ _ = Formula.conj _ _; rw [ih]

theorem bundleRight {mode : Mode} {h : History S N P G} {g : Context S N P G}
    (R) (f : {K : List (Ty S.arity)} -> Slot R K -> Formula S N P G) (p : forall {K} (i : Slot R K), Derives mode h g (f i)) :
    Derives mode h g (bundle R f) := by
  induction R with
  | nil => exact .topR
  | cons K R ih => exact .withR (p .here) (ih (fun i => f (.there i)) (fun i => p (.there i)))

theorem bundleLeft {h : History S N P G} (f : {K : List (Ty S.arity)} -> Slot R K -> Formula S N P G) {K} (i : Slot R K) :
    CutFree h [bundle R f] (f i) := by
  induction i with
  | here => exact .withL1 .id
  | there i ih => exact .withL2 (ih (fun j => f (.there j)))

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
