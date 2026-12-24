import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic.Tree

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
open Kernel.Predicate (Slot)
open Nested
variable {S : Signature} {N : List (Ty S.arity)} {P R : List (List (Ty S.arity))}

abbrev Equations (S : Signature) (N : List (Ty S.arity)) (P R : List (List (Ty S.arity))) :=
  {K : List (Ty S.arity)} -> Slot R K -> Kernel.Predicate.Template S N P K

/-- A family translation collects locals across every outer equation. -/
structure FamilyLifted (f : Equations S N P R) where
  signature : List (List (Ty S.arity))
  catalogue : Catalogue S N P signature
  context : Equations S N (P ++ signature) R
  checked : forall {K} (i : Slot R K), accepted (context i) = true
  reconstruct : forall {K} (i : Slot R K), expand catalogue (context i) = f i

private def cons {A : Type} {K : A} {R : List A} {X : A -> Type} (x : X K)
    (xs : {J : A} -> Slot R J -> X J) : {J : A} -> Slot (K :: R) J -> X J :=
  fun i => match i with | .here => x | .there j => xs j

def FamilyLifted.nil (f : Equations S N P []) : FamilyLifted f where
  signature := []
  catalogue := Catalogue.empty
  context := fun i => nomatch i
  checked := fun i => nomatch i
  reconstruct := fun i => nomatch i

def FamilyLifted.cons {K} (f : Equations S N P (K :: R)) (x : Lifted (f .here))
    (y : FamilyLifted (fun i => f (.there i))) : FamilyLifted f where
  signature := x.signature ++ y.signature
  catalogue := x.catalogue.append y.catalogue
  context := Automatic.cons (rename leftInjection x.context) (fun i => rename rightInjection (y.context i))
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
    allSlots (fun i => supported (f i)) = true -> FamilyLifted f
  | [], f, _ => .nil f
  | _ :: _, f, h => .cons f (prepare (f .here) (Bool.and_eq_true_iff.mp h).1)
      (prepareFamily (fun i => f (.there i)) (Bool.and_eq_true_iff.mp h).2)

def FamilyLifted.specification {f : Equations S N P P} (x : FamilyLifted f) : Extraction.Specification S N P x.signature where
  context := x.context
  localBody := x.catalogue.body

theorem FamilyLifted.accepted {f : Equations S N P P} (x : FamilyLifted f) :
    Extraction.check x.specification = true :=
  Bool.and_eq_true_iff.mpr (.intro ((allSlotsTrue _).mpr x.checked) ((allSlotsTrue _).mpr x.catalogue.checked))

theorem FamilyLifted.sourceBody {f : Equations S N P P} (x : FamilyLifted f) {K} (i : Slot P K) :
    (Extraction.source x.specification x.accepted).body i = f i := x.reconstruct i

def check (f : Kernel.Predicate.Family.System S N P) : Bool := allSlots (fun i => supported (f.body i))

def plan (f : Kernel.Predicate.Family.System S N P) (h : check f = true) : FamilyLifted f.body := prepareFamily f.body h

def result (f : Kernel.Predicate.Family.System S N P) (h : check f = true) : Assignment S N P :=
  Extraction.result (plan f h).specification (plan f h).accepted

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
    (Extraction.source (plan f h).specification (plan f h).accepted).body i = f.body i := (plan f h).sourceBody i

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
