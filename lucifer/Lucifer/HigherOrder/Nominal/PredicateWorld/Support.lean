import Lucifer.HigherOrder.Nominal.PredicateWorld.Quantification
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Semantics

namespace Lucifer.HigherOrder.Nominal.PredicateWorld
open Lucifer.Nominal.Sets
open Inductive (predicateSpace)
open Inductive.Kernel.Predicate (Slot valuationSpace)

/-- A specified support bound, stronger than existence of some finite support. -/
def SupportedBy {X Y : Space} (E : List Lucifer.Nominal.Name) (f : Map X Y) : Prop :=
  (functionAction X Y).Supports E f.toFun

namespace SupportedBy
variable {X Y Z W : Space} {E : List Lucifer.Nominal.Name}

theorem equiv {f : Map X Y} (h : SupportedBy E f) (p : Permutation) (hp : p.Fixes E) (x : X.Carrier) :
    f.toFun (X.action.act p x) = Y.action.act p (f.toFun x) := functionSupport.mp h p hp x

theorem ofEquiv {f : Map X Y}
    (h : forall p, p.Fixes E -> forall x, f.toFun (X.action.act p x) = Y.action.act p (f.toFun x)) :
    SupportedBy E f := functionSupport.mpr h

theorem fixed {f : Map X Y} (h : SupportedBy E f) : (X.arrow Y).action.Supports E f :=
  fun p hp => Map.ext (h p hp)

theorem ofFixed {f : Map X Y} (h : (X.arrow Y).action.Supports E f) : SupportedBy E f :=
  fun p hp => congrArg Map.toFun (h p hp)

theorem value {f : Map X Y} (hf : SupportedBy E f) {x : X.Carrier} (hx : X.action.Supports E x) :
    Y.action.Supports E (f.toFun x) :=
  fun p hp => (hf.equiv p hp x).symm.trans (congrArg f.toFun (hx p hp))

theorem compose {f : Map Y Z} {g : Map X Y} (hf : SupportedBy E f) (hg : SupportedBy E g) :
    SupportedBy E (f.compose g) := ofEquiv (by intro p hp x; change f.toFun (g.toFun (X.action.act p x)) = _; rw [hg.equiv p hp, hf.equiv p hp]; rfl)

theorem pair {f : Map X Y} {g : Map X Z} (hf : SupportedBy E f) (hg : SupportedBy E g) :
    SupportedBy E (f.pair g) := ofEquiv (fun p hp x => Prod.ext (hf.equiv p hp x) (hg.equiv p hp x))

theorem first : SupportedBy E (Map.first X Y) := ofEquiv (fun _ _ _ => rfl)
theorem second : SupportedBy E (Map.second X Y) := ofEquiv (fun _ _ _ => rfl)
theorem identity : SupportedBy E (Map.identity X) := ofEquiv (fun _ _ _ => rfl)

theorem constant (y : Y.Carrier) (h : Y.action.Supports E y) : SupportedBy E (Map.constant X y) :=
  ofEquiv (fun p hp _ => (h p hp).symm)

theorem application : SupportedBy E (Map.application X Y) := ofEquiv (by
  intro p _ x
  change Y.action.act p (x.1.toFun (X.action.act p.inverse (X.action.act p x.2))) = _
  rw [X.action.cancelLeft]
  rfl)

theorem curry {f : Map (X.product Y) Z} (hf : SupportedBy E f) : SupportedBy E (Map.curry f) := ofEquiv (by
  intro p hp x
  apply Map.ext
  funext y
  have h := hf.equiv p hp (x,Y.action.act p.inverse y)
  change f.toFun (X.action.act p x,Y.action.act p (Y.action.act p.inverse y)) = _ at h
  rw [Y.action.cancelRight] at h
  exact h)

theorem tuple {n : Nat} (Y : Fin n -> Space) (fs : (i : Fin n) -> Map X (Y i))
    (h : forall i, SupportedBy E (fs i)) : SupportedBy E (Map.tuple Y fs) :=
  ofEquiv (fun p hp x => funext (fun i => (h i).equiv p hp x))

theorem slots {A : Type} {P : List A} (Y : A -> Space) (fs : {a : A} -> Slot P a -> Map X (Y a))
    (h : forall {a} (i : Slot P a), SupportedBy E (fs i)) : SupportedBy E (Slot.tuple Y fs) :=
  ofEquiv (by intro p hp x; funext a i; exact (h i).equiv p hp x)

theorem project {A : Type} {P : List A} (Y : A -> Space) {a} (i : Slot P a) :
    SupportedBy E (Slot.project Y i) := ofEquiv (fun _ _ _ => rfl)

theorem equal (X : Space) : SupportedBy E (equality X) :=
  ofEquiv (fun p _ _ => propext (.intro (X.action.injective p) (congrArg (X.action.act p))))

theorem name (D : NameDomain X) : SupportedBy E D.asMap := ofEquiv (fun p _ a => D.equivariant p a)

theorem fresh (D : NameDomain X) : SupportedBy E (D.freshness (Y := Y)) := by
  apply ofEquiv
  intro p _ x
  apply propext
  constructor
  . intro h
    let .intro a (.intro eq ha) := h
    refine .intro (p.unapply a) (.intro ?_ ?_)
    . apply X.action.injective p
      change X.action.act p x.1 = D.atom a at eq
      rw [eq, <- D.equivariant, p.rightInv]
    . have h := freshTransport ha p.inverse
      change Fresh Y (p.unapply a) (Y.action.act p.inverse (Y.action.act p x.2)) at h
      simpa only [Y.action.cancelLeft] using h
  . intro h
    let .intro a (.intro eq ha) := h
    exact .intro (p.apply a) (.intro ((congrArg (X.action.act p) eq).trans (D.equivariant p a).symm) (freshTransport ha p))

variable {M : ResourceModel} (R : ResourceAction M)

theorem tensor : SupportedBy E R.tensor := ofEquiv (by
  intro p _ x
  exact ResourceAction.Assertion.ext R (R.starRename p x.1.predicate.toFun x.2.predicate.toFun))
theorem lolli : SupportedBy E R.lolli := ofEquiv (by
  intro p _ x
  exact ResourceAction.Assertion.ext R (R.wandRename p x.1.predicate.toFun x.2.predicate.toFun))
theorem conj : SupportedBy E R.conj := ofEquiv (fun _ _ _ => ResourceAction.Assertion.ext R rfl)
theorem plus : SupportedBy E R.plus := ofEquiv (fun _ _ _ => ResourceAction.Assertion.ext R rfl)
theorem bang : SupportedBy E R.bang := ofEquiv (fun p _ x => ResourceAction.Assertion.ext R (R.bangRename p x.predicate.toFun))
theorem one : R.assertions.action.Supports E R.one := by
  intro p _
  apply ResourceAction.Assertion.ext R
  funext r
  exact propext (R.discard p.inverse r)
theorem top : R.assertions.action.Supports E R.top := fun _ _ => ResourceAction.Assertion.ext R rfl
theorem zero : R.assertions.action.Supports E R.zero := fun _ _ => ResourceAction.Assertion.ext R rfl
theorem all (X : Space) : SupportedBy E (R.universal X) := ofEquiv (fun p _ x => R.allRename p x)
theorem ex (X : Space) : SupportedBy E (R.existential X) := ofEquiv (fun p _ x => R.exRename p x)
theorem nabla : SupportedBy E R.generic := ofEquiv (fun p _ x => R.nablaRename p x)

variable {S : Signature} {N : List (Ty S.arity)}

theorem test (M : Scoped.SupportedModel S N) : SupportedBy E M.test := ofEquiv (by
  intro p _ x
  apply ResourceAction.Assertion.ext M.action
  funext r
  exact propext (and_congr (M.action.discard p.inverse r).symm Iff.rfl))

theorem term (M : Scoped.SupportedModel S N) {G s} (t : Term S G s) :
    SupportedBy M.parameters (denote M.toModel t) := ofEquiv (evalEquivariant M.toParameterModel t)

theorem arguments (M : Scoped.SupportedModel S N) {G K} (args : Substitution S K G) :
    SupportedBy M.parameters (Inductive.argumentEnvironment M args) := by
  induction K with
  | nil => exact ofEquiv (fun _ _ _ => rfl)
  | cons s K ih => exact (term M (args .here)).pair (ih (fun i => args (.there i)))

theorem least (M : Scoped.SupportedModel S N) (P : List (List (Ty S.arity))) :
    SupportedBy E (Inductive.Kernel.Predicate.Family.leastOperation M P) :=
  ofEquiv (fun p _ f => Inductive.Kernel.Predicate.Family.leastRename M f p)

end SupportedBy
end Lucifer.HigherOrder.Nominal.PredicateWorld
