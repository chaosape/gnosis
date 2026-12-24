import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep.Tree

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep
open Kernel.Predicate (Slot)
open Nested
open Automatic (leftInjection rightInjection acceptedRename)
variable {S : Signature} {N : List (Ty S.arity)} {P R : List (List (Ty S.arity))}

abbrev Equations (S : Signature) (N : List (Ty S.arity)) (P R : List (List (Ty S.arity))) :=
  {K : List (Ty S.arity)} -> Slot R K -> Kernel.Predicate.Template S N P K

/-- A family translation collects locals across every outer equation. -/
structure FamilyPlan (f : Equations S N P R) where
  signature : List (List (Ty S.arity))
  chain : Dependent.Chain S N P signature
  context : Equations S N (P ++ signature) R
  checked : forall {K} (i : Slot R K), accepted (context i) = true
  reconstruct : forall {K} (i : Slot R K), expand chain (context i) = f i

private def cons {A : Type} {K : A} {R : List A} {X : A -> Type} (x : X K)
    (xs : {J : A} -> Slot R J -> X J) : {J : A} -> Slot (K :: R) J -> X J :=
  fun i => match i with | .here => x | .there j => xs j

def FamilyPlan.nil (f : Equations S N P []) : FamilyPlan f where
  signature := []
  chain := Dependent.Chain.nil
  context := fun i => nomatch i
  checked := fun i => nomatch i
  reconstruct := fun i => nomatch i

def FamilyPlan.cons {K} (f : Equations S N P (K :: R)) (x : Plan (f .here))
    (y : FamilyPlan (fun i => f (.there i))) : FamilyPlan f where
  signature := x.signature ++ y.signature
  chain := Dependent.append x.chain y.chain
  context := Deep.cons (Automatic.rename leftInjection x.context) (fun i => Automatic.rename rightInjection (y.context i))
  checked := by
    intro J i
    cases i with
    | here => exact (acceptedRename _ x.context).trans x.checked
    | there j => exact (acceptedRename _ (y.context j)).trans (y.checked j)
  reconstruct := by
    intro J i
    cases i with
    | here => exact (expandLeft _ _ x.context).trans x.reconstruct
    | there j => exact (expandRight _ _ (y.context j)).trans (y.reconstruct j)

def prepareFamily : {R : List (List (Ty S.arity))} -> (f : Equations S N P R) ->
    allSlots (fun i => supported (f i)) = true -> FamilyPlan f
  | [], f, _ => .nil f
  | _ :: _, f, h => .cons f (prepare (f .here) (Bool.and_eq_true_iff.mp h).1)
      (prepareFamily (fun i => f (.there i)) (Bool.and_eq_true_iff.mp h).2)

def FamilyPlan.specification {f : Equations S N P P} (x : FamilyPlan f) : Dependent.Specification S N P x.signature where
  context := x.context
  chain := x.chain

theorem FamilyPlan.accepted {f : Equations S N P P} (x : FamilyPlan f) :
    Dependent.check x.specification = true :=
  (allSlotsTrue _).mpr x.checked

theorem FamilyPlan.sourceBody {f : Equations S N P P} (x : FamilyPlan f) {K} (i : Slot P K) :
    (Dependent.source x.specification x.accepted).body i = f i := x.reconstruct i

def check (f : Kernel.Predicate.Family.System S N P) : Bool := allSlots (fun i => supported (f.body i))

def plan (f : Kernel.Predicate.Family.System S N P) (h : check f = true) : FamilyPlan f.body := prepareFamily f.body h

def result (f : Kernel.Predicate.Family.System S N P) (h : check f = true) : Assignment S N P :=
  Dependent.result (plan f h).specification (plan f h).accepted

def compile (f : Kernel.Predicate.Family.System S N P) : Option (Assignment S N P) :=
  if h : check f = true then some (result f h) else none

theorem compileSome (f : Kernel.Predicate.Family.System S N P) (a : Assignment S N P) :
    compile f = some (@a) <-> exists h : check f = true, @Eq (Assignment S N P) (result f h) a := by
  unfold compile
  split <;> simp_all

theorem compileNone (f : Kernel.Predicate.Family.System S N P) : compile f = none <-> check f = false := by
  unfold compile
  split <;> simp_all

theorem compileSuccess (f : Kernel.Predicate.Family.System S N P) : (compile f).isSome = check f := by
  unfold compile
  split <;> simp_all

theorem sourceBody (f : Kernel.Predicate.Family.System S N P) (h : check f = true) {K} (i : Slot P K) :
    (Dependent.source (plan f h).specification (plan f h).accepted).body i = f.body i := (plan f h).sourceBody i

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep
