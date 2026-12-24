import Lucifer.Semantics.Resource

namespace Lucifer
open Formula

/-- A total commutative monoid and an arbitrary exact resource predicate per atom. -/
structure Model where
  Resource : Type
  unit : Resource
  mul : Resource -> Resource -> Resource
  leftId : forall x, mul unit x = x
  comm : forall x y, mul x y = mul y x
  assoc : forall x y z, mul (mul x y) z = mul x (mul y z)
  val : Nat -> Resource -> Prop

namespace Model
variable (M : Model)

/-- The graph of a total operation is a partial operation defined on every pair. -/
def toPartial : PartialModel where
  Resource := M.Resource
  unit := M.unit
  Join x y r := r = M.mul x y
  unique h k := h.trans k.symm
  leftId x r := by rw [M.leftId]
  comm := fun h => h.trans (M.comm _ _)
  reassoc := by
    intro x y z xy r j k
    subst xy
    exact .intro (M.mul y z) (.intro rfl (k.trans (M.assoc x y z)))
  val := M.val

abbrev Pred := M.Resource -> Prop

def emp : M.Pred := fun r => r = M.unit

def star (P Q : M.Pred) : M.Pred :=
  fun r => Exists fun x => Exists fun y => r = M.mul x y /\ P x /\ Q y

theorem starIntro {P Q : M.Pred} {x y : M.Resource} (hx : P x) (hy : Q y) :
    M.star P Q (M.mul x y) :=
  .intro x (.intro y (.intro rfl (.intro hx hy)))

theorem starCases {P Q : M.Pred} {r : M.Resource} {goal : Prop}
    (h : M.star P Q r)
    (k : forall x y, r = M.mul x y -> P x -> Q y -> goal) : goal := by
  let .intro x (.intro y (.intro e pair)) := h
  exact k x y e pair.left pair.right

def wand (P Q : M.Pred) : M.Pred :=
  fun r => forall x, P x -> Q (M.mul x r)

theorem residual (P Q R : M.Pred) :
    (forall r, M.star P Q r -> R r) <-> (forall y, Q y -> M.wand P R y) := by
  constructor
  . exact fun h y hy x hx => h _ (M.starIntro hx hy)
  . intro h r hr
    apply M.starCases hr
    rintro x y rfl hx hy
    exact h y hy x hx

theorem star_comm (P Q : M.Pred) : M.star P Q = M.star Q P :=
  M.toPartial.star_comm P Q

theorem star_assoc (P Q R : M.Pred) :
    M.star (M.star P Q) R = M.star P (M.star Q R) :=
  M.toPartial.star_assoc P Q R

theorem emp_star (P : M.Pred) : M.star M.emp P = P :=
  M.toPartial.emp_star P

/-- Every argument extends a total resource, with a uniquely prescribed result. -/
theorem toPartial_wand (P Q : M.Pred) : M.toPartial.wand P Q = M.wand P Q := by
  funext r
  apply propext
  constructor
  . exact fun h x hx => h x (M.mul x r) rfl hx
  . intro h x s j hx
    change s = M.mul x r at j
    subst s
    exact h x hx

def interp : Formula -> M.Pred
  | atom n => M.val n
  | one => M.emp
  | A ** B => M.star (interp A) (interp B)
  | A -o B => M.wand (interp A) (interp B)
  | A & B => fun r => interp A r /\ interp B r
  | plus A B => fun r => interp A r \/ interp B r
  | top => fun _ => True
  | zero => fun _ => False
  | bang A => fun r => r = M.unit /\ interp A r

def context : Context -> M.Pred
  | [] => M.emp
  | A :: G => M.star (M.interp A) (context G)

/-- Sequent validity in a single model is inclusion of resource predicates. -/
def Valid (G : Context) (C : Formula) : Prop :=
  forall r, M.context G r -> M.interp C r

/-- The embedding preserves all formulas, including nested implications. -/
theorem toPartial_interp (A : Formula) : M.toPartial.interp A = M.interp A := by
  induction A with
  | atom | one | top | zero => rfl
  | bang _ ih =>
    rw [PartialModel.interp, interp, ih]
    rfl
  | tensor _ _ ih1 ih2 | conj _ _ ih1 ih2 | plus _ _ ih1 ih2 =>
    simp only [PartialModel.interp, interp, ih1, ih2]
    <;> rfl
  | lolli _ _ ih1 ih2 =>
    rw [PartialModel.interp, interp, ih1, ih2, M.toPartial_wand]

theorem toPartial_context (G : Context) : M.toPartial.context G = M.context G := by
  induction G with
  | nil => rfl
  | cons A G ih =>
    rw [PartialModel.context, context, M.toPartial_interp, ih]
    rfl

theorem toPartial_valid (G : Context) (C : Formula) :
    M.toPartial.Valid G C <-> M.Valid G C := by
  unfold PartialModel.Valid Valid
  rw [M.toPartial_context, M.toPartial_interp]
  rfl

theorem singleton (A : Formula) : M.context [A] = M.interp A := by
  rw [<- M.toPartial_context, M.toPartial.singleton, M.toPartial_interp]

theorem append (G D : Context) : M.context (G ++ D) = M.star (M.context G) (M.context D) := by
  rw [<- M.toPartial_context, M.toPartial.append, M.toPartial_context, M.toPartial_context]
  rfl

theorem perm {G D : Context} (p : G.Perm D) : M.context G = M.context D := by
  rw [<- M.toPartial_context, M.toPartial.perm p, M.toPartial_context]

end Model
end Lucifer
