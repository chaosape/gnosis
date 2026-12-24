import Lucifer.Inductive.General.Syntax
import Lucifer.Semantics.Algebra

/-! Independent complete-lattice semantics with a designated family of
    invariant interpretations. Taking every element as designated gives
    ordinary least fixed points. A smaller family gives Henkin semantics.
    Admissibility is required and proved for concrete models, not postulated
    as an object-logic axiom. -/
namespace Lucifer.Inductive.General

structure Model extends AlgebraModel where
  inf : (Carrier -> Prop) -> Carrier
  infGlb : forall (s : Carrier -> Prop) (x : Carrier),
    le x (inf s) <-> forall y, s y -> le x y
  designated : Carrier -> Prop

namespace Model
variable (m : Model)

def Monotone (f : m.Carrier -> m.Carrier) : Prop :=
  forall {x y}, m.le x y -> m.le (f x) (f y)

def leastFixed (f : m.Carrier -> m.Carrier) : m.Carrier :=
  m.inf (fun x => m.designated x /\ m.le (f x) x)

theorem leastInduction {f : m.Carrier -> m.Carrier} {x}
    (hx : m.designated x) (pre : m.le (f x) x) : m.le (m.leastFixed f) x :=
  (m.infGlb _ _).mp (m.refl _) x (.intro hx pre)

theorem leastFold {f : m.Carrier -> m.Carrier} (mono : m.Monotone f) :
    m.le (f (m.leastFixed f)) (m.leastFixed f) := by
  apply (m.infGlb _ _).mpr
  intro x hx
  exact m.trans (mono (m.leastInduction hx.left hx.right)) hx.right

theorem leastUnfold {f : m.Carrier -> m.Carrier} (mono : m.Monotone f)
    (good : m.designated (f (m.leastFixed f))) :
    m.le (m.leastFixed f) (f (m.leastFixed f)) :=
  m.leastInduction good (mono (m.leastFold mono))

mutual
  def interp : Formula -> m.Carrier
    | .atom n => m.val n
    | .one => m.unit
    | .zero => m.least
    | .top => m.greatest
    | .tensor a b => m.mul (interp a) (interp b)
    | .lolli a b => m.hom (interp a) (interp b)
    | .conj a b => m.meet (interp a) (interp b)
    | .plus a b => m.join (interp a) (interp b)
    | .bang a => m.box (interp a)
    | .mu b => m.leastFixed (body b)
  def body : Body -> m.Carrier -> m.Carrier
    | .recur, x => x
    | .fixed a, _ => interp a
    | .tensor a b, x => m.mul (body a x) (body b x)
    | .lolli a b, x => m.hom (interp a) (body b x)
    | .conj a b, x => m.meet (body a x) (body b x)
    | .plus a b, x => m.join (body a x) (body b x)
    | .bang a, x => m.box (body a x)
end

def Admissible : Prop := forall a, m.designated (m.interp a)

theorem bodyMonotone (b : Body) : m.Monotone (m.body b) := by
  intro x y h
  cases b with
  | recur => exact h
  | fixed => exact m.refl _
  | tensor a b => exact m.mono (bodyMonotone a h) (bodyMonotone b h)
  | lolli a b =>
    exact (m.residual _ _ _).mp (m.trans (m.evalHom _ _) (bodyMonotone b h))
  | conj a b =>
    have p := (m.glb _ _ _).mp (m.refl (m.body (.conj a b) x))
    exact (m.glb _ _ _).mpr (.intro (m.trans p.left (bodyMonotone a h))
      (m.trans p.right (bodyMonotone b h)))
  | plus a b =>
    have p := (m.lub _ _ _).mp (m.refl (m.body (.plus a b) y))
    exact (m.lub _ _ _).mpr (.intro (m.trans (bodyMonotone a h) p.left)
      (m.trans (bodyMonotone b h) p.right))
  | bang a => exact m.boxMono (bodyMonotone a h)
termination_by structural b

theorem interpFill (b : Body) (i : Formula) : m.interp (b.fill i) = m.body b (m.interp i) := by
  cases b with
  | recur | fixed => rfl
  | tensor a b | lolli a b | conj a b | plus a b =>
    simp only [Body.fill, interp, body]
    first
    | rw [interpFill a i, interpFill b i]
    | rw [interpFill b i]
  | bang a => simp only [Body.fill, interp, body, interpFill a i]
termination_by structural b

theorem fixedPoint (good : m.Admissible) (b : Body) :
    m.body b (m.interp (.mu b)) = m.interp (.mu b) := by
  apply m.antisymm (m.leastFold (m.bodyMonotone b))
  apply m.leastUnfold (m.bodyMonotone b)
  change m.designated (m.body b (m.interp (.mu b)))
  rw [<- m.interpFill]
  exact good _

def context : Context -> m.Carrier
  | [] => m.unit
  | a :: g => m.mul (m.interp a) (context g)

def Valid (g : Context) (c : Formula) : Prop := m.le (m.context g) (m.interp c)

theorem singleton (a : Formula) : m.context [a] = m.interp a := by
  rw [context, context, m.comm, m.leftId]

theorem append (g d : Context) : m.context (g ++ d) = m.mul (m.context g) (m.context d) := by
  induction g with
  | nil => exact (m.leftId _).symm
  | cons a g ih => simp only [List.cons_append, context, ih, m.assoc]

theorem perm {g d : Context} (p : g.Perm d) : m.context g = m.context d := by
  induction p with
  | nil => rfl
  | cons a _ ih => rw [context, context, ih]
  | swap a b g =>
    simp only [context]
    rw [<- m.assoc, m.comm (m.interp b), m.assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem reusable {g : Context} (h : Reusable g) : m.le (m.context g) (m.box (m.context g)) := by
  induction g with
  | nil => exact m.boxUnit
  | cons a g ih =>
    let .intro b hb := h a (.head _)
    subst a
    exact m.trans (m.mono (m.dig _) (ih h.tail)) (m.boxMul _ _)

end Model

/-- Validity includes ordinary complete resource algebras and the smaller
    designated families needed for cut-free completeness. -/
def Valid (g : Context) (c : Formula) : Prop :=
  forall m : Model, m.Admissible -> m.Valid g c

end Lucifer.Inductive.General
