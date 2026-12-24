import Lucifer.Semantics.Partial

/-! A genuinely partial resource model. Each index denotes an exclusive slot.
    Resources are arbitrary sets of slots, with no finiteness assumption. -/
namespace Lucifer.Slots
open Formula

abbrev Resource := Nat -> Bool

def single (i : Nat) : Resource := fun k => Nat.beq k i

def union (x y : Resource) : Resource := fun k => x k || y k

private def merge (x y r : Bool) : Prop :=
  (x && y) = false /\ r = (x || y)

def Join (x y r : Resource) : Prop := forall k, merge (x k) (y k) (r k)

-- Reassociation is local to a slot. The intermediate bit is forced by union.
private theorem regroup (x y z xy r : Bool) :
    merge x y xy -> merge xy z r -> merge y z (y || z) /\ merge x (y || z) r := by
  unfold merge
  revert x y z xy r
  decide

def model : PartialModel where
  Resource := Resource
  unit := fun _ => false
  Join := Join
  unique := by
    intro x y r s h k
    funext i
    exact (h i).right.trans (k i).right.symm
  leftId := by
    intro x r
    constructor
    . intro h
      funext i
      exact (h i).right
    . rintro rfl i
      exact And.intro rfl rfl
  comm := by
    intro x y r h i
    unfold merge
    rw [Bool.and_comm, Bool.or_comm]
    exact h i
  reassoc := by
    intro x y z xy r j k
    have h := fun i => regroup _ _ _ _ _ (j i) (k i)
    exact .intro (union y z) (.intro (fun i => (h i).left) (fun i => (h i).right))
  val := fun i r => r = single i

/-- A singleton extends a resource exactly when its slot is free. -/
theorem compatible (i : Nat) (r : Resource) :
    model.Compatible (single i) r <-> r i = false := by
  constructor
  . intro h
    let .intro s j := h
    have e := (j i).left
    simpa only [single, Nat.beq_refl, Bool.true_and] using e
  . intro free
    refine .intro (union (single i) r) ?_
    intro k
    refine And.intro ?_ rfl
    cases bit : single i k with
    | false => rfl
    | true =>
      have eq : k = i := Nat.eq_of_beq_eq_true bit
      subst k
      rw [free]
      rfl

theorem distinct (i j : Nat) :
    model.Compatible (single i) (single j) <-> Not (i = j) := by
  rw [compatible]
  constructor
  . rintro h rfl
    exact Bool.false_ne_true (h.symm.trans (Nat.beq_refl i))
  . intro neq
    cases bit : single j i with
    | false => rfl
    | true => exact False.elim (neq (Nat.eq_of_beq_eq_true bit))

/-- The only possible tensor resource is the union of two distinct slots. -/
theorem tensor (i j : Nat) (r : Resource) :
    model.interp (atom i ** atom j) r <-> Not (i = j) /\ r = union (single i) (single j) := by
  constructor
  . intro h
    apply model.starCases h
    intro x y join hx hy
    change x = single i at hx
    change y = single j at hy
    subst x y
    exact And.intro ((distinct i j).mp (.intro r join)) (funext fun k => (join k).right)
  . rintro h
    let .intro neq eq := h
    subst r
    let .intro s join := (distinct i j).mpr neq
    have e : s = union (single i) (single j) := funext fun k => (join k).right
    rw [<- e]
    exact model.starIntro join rfl rfl

/-- An occupied slot forbids exactly the extension demanded by the atom. -/
theorem wandZero (i : Nat) (r : Resource) :
    model.interp (atom i -o zero) r <-> r i = true := by
  constructor
  . intro h
    cases eq : r i with
    | true => rfl
    | false =>
      let .intro s j := (compatible i r).mpr eq
      exact False.elim (h _ s j rfl)
  . intro occupied x s j hx
    change x = single i at hx
    subst x
    have free := (compatible i r).mp (.intro s j)
    rw [occupied] at free
    contradiction

end Lucifer.Slots
