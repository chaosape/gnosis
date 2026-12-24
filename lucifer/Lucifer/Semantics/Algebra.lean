import Lucifer.Syntax

/-! Algebraic semantics for propositional intuitionistic linear logic.
    The laws concern elements of a partially ordered set. In particular,
    meet need not distribute over join, and the unit need not be top. -/
namespace Lucifer
open Formula

/-- A bounded commutative residuated lattice with a linear exponential
    and a valuation of the atoms. -/
structure AlgebraModel where
  Carrier : Type
  le : Carrier -> Carrier -> Prop
  refl : forall x, le x x
  trans : forall {x y z}, le x y -> le y z -> le x z
  antisymm : forall {x y}, le x y -> le y x -> x = y
  unit : Carrier
  mul : Carrier -> Carrier -> Carrier
  hom : Carrier -> Carrier -> Carrier
  leftId : forall x, mul unit x = x
  comm : forall x y, mul x y = mul y x
  assoc : forall x y z, mul (mul x y) z = mul x (mul y z)
  residual : forall x y z, le (mul x y) z <-> le y (hom x z)
  meet : Carrier -> Carrier -> Carrier
  join : Carrier -> Carrier -> Carrier
  greatest : Carrier
  least : Carrier
  glb : forall x y z, le x (meet y z) <-> le x y /\ le x z
  lub : forall x y z, le (join x y) z <-> le x z /\ le y z
  leTop : forall x, le x greatest
  botLe : forall x, le least x
  box : Carrier -> Carrier
  boxMono : forall {x y}, le x y -> le (box x) (box y)
  boxUnit : le unit (box unit)
  boxMul : forall x y, le (mul (box x) (box y)) (box (mul x y))
  unbox : forall x, le (box x) x
  dig : forall x, le (box x) (box (box x))
  drop : forall x, le (box x) unit
  copy : forall x, le (box x) (mul (box x) (box x))
  val : Nat -> Carrier

namespace AlgebraModel
variable (M : AlgebraModel)

theorem monoRight (x : M.Carrier) {y z} (h : M.le y z) : M.le (M.mul x y) (M.mul x z) :=
  (M.residual _ _ _).mpr (M.trans h ((M.residual _ _ _).mp (M.refl _)))

theorem monoLeft {x y} (h : M.le x y) (z : M.Carrier) : M.le (M.mul x z) (M.mul y z) := by
  rw [M.comm x z, M.comm y z]
  exact M.monoRight z h

theorem mono {x y u v} (h : M.le x y) (k : M.le u v) : M.le (M.mul x u) (M.mul y v) :=
  M.trans (M.monoLeft h u) (M.monoRight y k)

theorem evalHom (x y : M.Carrier) : M.le (M.mul x (M.hom x y)) y :=
  (M.residual _ _ _).mpr (M.refl _)

def interp : Formula -> M.Carrier
  | atom i => M.val i
  | one => M.unit
  | A ** B => M.mul (interp A) (interp B)
  | A -o B => M.hom (interp A) (interp B)
  | A & B => M.meet (interp A) (interp B)
  | plus A B => M.join (interp A) (interp B)
  | top => M.greatest
  | zero => M.least
  | bang A => M.box (interp A)

def context : Context -> M.Carrier
  | [] => M.unit
  | A :: G => M.mul (M.interp A) (context G)

def Valid (G : Context) (C : Formula) : Prop := M.le (M.context G) (M.interp C)

theorem singleton (A : Formula) : M.context [A] = M.interp A := by
  rw [context, context, M.comm, M.leftId]

theorem append (G D : Context) : M.context (G ++ D) = M.mul (M.context G) (M.context D) := by
  induction G with
  | nil => simp only [List.nil_append, context, M.leftId]
  | cons A G ih => simp only [List.cons_append, context, ih, M.assoc]

theorem perm {G D : Context} (p : G.Perm D) : M.context G = M.context D := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [context, context, ih]
  | swap A B G =>
    simp only [context]
    rw [<- M.assoc, M.comm (M.interp B), M.assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- A tensor of boxed elements is itself a fixed point of the exponential. -/
theorem reusable {G : Context} (g : Reusable G) : M.le (M.context G) (M.box (M.context G)) := by
  induction G with
  | nil => exact M.boxUnit
  | cons B G ih =>
    let .intro A eq := g (.head _)
    subst B
    exact M.trans (M.mono (M.dig (M.interp A)) (ih g.tail)) (M.boxMul _ _)

end AlgebraModel

/-- Validity across all algebras and atom valuations. -/
def AlgebraValid (G : Context) (C : Formula) : Prop := forall M : AlgebraModel, M.Valid G C

end Lucifer
