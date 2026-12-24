import Lucifer.Semantics

/-! Two independent counts. Surplus in the first count may be discarded.
    The second count must be accounted for exactly. -/
namespace Lucifer.Budget
open Formula

abbrev Stock := Prod Nat Nat

def add (x y : Stock) : Stock := (x.1 + y.1, x.2 + y.2)

/-- Atom i costs at least one disposable token and no strict tokens.
    Every other atom costs one strict token. -/
def price (i n : Nat) (r : Stock) : Prop :=
  if n = i then 1 <= r.1 /\ r.2 = 0 else r.2 = 1

abbrev counts (i : Nat) : Model where
  Resource := Stock
  unit := (0, 0)
  mul := add
  leftId := by
    intro x
    exact Prod.ext (Nat.zero_add _) (Nat.zero_add _)
  comm := by
    intro x y
    exact Prod.ext (Nat.add_comm _ _) (Nat.add_comm _ _)
  assoc := by
    intro x y z
    exact Prod.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)
  val := price i

abbrev model (i : Nat) : ResourceModel where
  pcm := (counts i).toPartial
  discard r := (r : Stock).2 = 0
  empty := rfl
  combine := by
    intro x y r j dx dy
    change r = add x y at j
    subst r
    change (x : Stock).2 + (y : Stock).2 = 0
    rw [dx, dy]
  extend := by
    intro n x y r j dx h
    change r = add x y at j
    subst r
    change price i n y at h
    change price i n (add x y)
    unfold price at h
    unfold price
    split at h <;> rename_i eq
    . rw [ite_eq_left eq]
      exact And.intro (Nat.le_trans h.left (Nat.le_add_left _ _))
        (by change (x : Stock).2 + (y : Stock).2 = 0; rw [dx, h.right])
    . rw [ite_eq_right eq]
      change (x : Stock).2 + (y : Stock).2 = 1
      rw [dx, h]

theorem affordable (i : Nat) : (model i).interp (one & atom i) ((1, 0) : Stock) := by
  apply And.intro rfl
  change price i i (1, 0)
  unfold price
  rw [ite_eq_left rfl]
  exact And.intro (Nat.le_refl _) rfl

theorem tooFew (i : Nat) :
    Not ((model i).interp (atom i ** atom i) ((1, 0) : Stock)) := by
  intro h
  apply (model i).pcm.starCases h
  intro x y j hx hy
  change ((1, 0) : Stock) = add x y at j
  change price i i x at hx
  change price i i y at hy
  unfold price at hx hy
  rw [ite_eq_left rfl] at hx hy
  have e : 1 = (x : Stock).1 + (y : Stock).1 := congrArg Prod.fst j
  have lower := Nat.add_le_add hx.left hy.left
  rw [<- e] at lower
  exact Nat.not_succ_le_self 1 lower

theorem notReusable (i : Nat) :
    Not ((model i).interp (!(atom i)) ((1, 0) : Stock)) := by
  intro h
  apply tooFew i
  apply (model i).pcm.starCases (((model i).bangPersistent _).copy h)
  intro x y j hx hy
  exact (model i).pcm.starIntro j ((model i).derelict hx) ((model i).derelict hy)

end Lucifer.Budget
