import Verifier.SessionMachine

/-! A disjoint union of two cursor machines. Local plans lift through
either injection. A path cannot change tags, even at a join. -/
namespace Gnosis.Verifier.Stream.Copy.ResourcePlan
open Gnosis.Libraries
open Protocol (Node)
variable {X Y J : Type}

private def point (m : Machine X) (n : Machine Y) : Sum X Y -> Object.Data
  | .inl x => .fork .leaf (m.point x)
  | .inr y => .fork (.fork .leaf .leaf) (n.point y)

def sum (m : Machine X) (n : Machine Y) : Machine (Sum X Y) where
  point := point m n
  injective := by
    intro x y eq
    cases x <;> cases y <;> simp [point] at eq
    . exact congrArg _ (m.injective eq)
    . exact congrArg _ (n.injective eq)
  step
    | i, .inl x, .inl y => m.step i x y
    | i, .inr x, .inr y => n.step i x y
    | _, _, _ => False
  start
    | a, .inl x => m.start a x
    | a, .inr y => n.start a y
  finish
    | a, .inl x, .inl y => m.finish a x y
    | a, .inr x, .inr y => n.finish a x y
    | _, _, _ => False

structure Part (m : Machine X) (n : Machine Y) (f : X -> Y) : Prop where
  injective : Function.Injective f
  start : forall a x, n.start a (f x) <-> m.start a x
  finish : forall a x y, n.finish a (f x) y -> exists u, y = f u /\ m.finish a x u
  forward : forall x y, m.step () x y -> n.step () (f x) (f y)
  backward : forall x y, n.step () (f x) y -> exists u, y = f u /\ m.step () x u

theorem left (m : Machine X) (n : Machine Y) : Part m (sum m n) Sum.inl where
  injective := fun _ _ => Sum.inl.inj
  start _ _ := Iff.rfl
  finish _ _ y h := by cases y with
    | inl y => exact .intro y (.intro rfl h)
    | inr => cases h
  forward _ _ h := h
  backward _ y h := by cases y with
    | inl y => exact .intro y (.intro rfl h)
    | inr => cases h

theorem right (m : Machine X) (n : Machine Y) : Part n (sum m n) Sum.inr where
  injective := fun _ _ => Sum.inr.inj
  start _ _ := Iff.rfl
  finish _ _ y h := by cases y with
    | inr y => exact .intro y (.intro rfl h)
    | inl => cases h
  forward _ _ h := h
  backward _ y h := by cases y with
    | inr y => exact .intro y (.intro rfl h)
    | inl => cases h

variable {m : Machine X} {n : Machine Y} {f : X -> Y}

theorem Part.plan (h : Part m n f) {a : Node} {b : J -> Node} {p : Plan J} {x y : X}
    (ok : p.means m b (m.finish a x) y)
    (ends : forall z, m.finish a x z -> n.finish a (f x) (f z)) :
    p.means n b (n.finish a (f x)) (f y) := by
  induction p generalizing y with
  | finish => exact ends _ ok
  | alt _ _ l r =>
    rcases ok with hl | hr
    . exact .inl (l hl)
    . exact .inr (r hr)
  | tick _ ih =>
    let .intro u (.intro step next) := ok
    exact .intro (f u) (.intro (h.forward _ _ step) (ih next))
  | child j _ ih =>
    refine .intro ((h.start ..).mpr ok.1) ?_
    intro v post
    let .intro u (.intro eq fin) := h.finish _ _ _ post
    subst v
    exact ih (ok.2 u fin)

private theorem valid {a : Node} {b : J -> Node} {p : Plan J} (hl : p.Valid m b a)
    (hr : p.Valid n b a) : p.Valid (sum m n) b a := by
  intro x ok
  cases x with
  | inl x => exact (left m n).plan (hl x ok) (fun _ e => e)
  | inr y => exact (right m n).plan (hr y ok) (fun _ e => e)

theorem combine (hl : Laws m) (hr : Laws n) : Laws (sum m n) where
  emptyLaw e := valid (hl.emptyLaw e) (hr.emptyLaw e)
  stopLaw e := valid (hl.stopLaw e) (hr.stopLaw e)
  emitLaw e := valid (hl.emitLaw e) (hr.emitLaw e)
  faultLaw e := valid (hl.faultLaw e) (hr.faultLaw e)
  joinLaw e := valid (hl.joinLaw e) (hr.joinLaw e)

theorem Part.boundary (h : Part m n f) {a : Node} {x y : X} (ok : Machine.Boundary m a x y) :
    Machine.Boundary n a (f x) (f y) := by
  refine .mk ((h.start ..).mpr ok.initial) ?_
  intro v post
  let .intro u (.intro eq fin) := h.finish _ _ _ post
  subst v
  exact h.forward _ _ (ok.terminal u fin)

theorem Part.reflect (h : Part m n f) {x y : X}
    (run : Flow.Run n.step Machine.script (f x) (f y)) : Flow.Run m.step Machine.script x y := by
  refine Flow.loopInduction (s := .atom ()) (step := n.step)
    (fun u v => forall a b, u = f a -> v = f b -> Flow.Run m.step Machine.script a b)
    ?_ ?_ run x y rfl rfl
  . intro _ a b l r
    rw [h.injective (l.symm.trans r)]
    exact Flow.done
  . intro u v z first tail a b eq last
    subst u
    let .intro t (.intro same step) := h.backward _ _ (Flow.atom.mp first)
    exact Flow.more (Flow.atom.mpr step) (tail t b same last)

end Gnosis.Verifier.Stream.Copy.ResourcePlan
