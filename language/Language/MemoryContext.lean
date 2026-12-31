import Language.ProgramContext
import Libraries.Memory.Heap

namespace Gnosis.Language.Memory

open Gnosis.Libraries.Memory

open Gnosis.Libraries.Object
open ProgramMachine.Linear (Context Atom fact key Unique Replace)

/- Existing service keys are 0, 1 and 2. Slots are even. The legacy
node predicate uses 3 modulo 6, allocation extents use 5 modulo 6
and individual bytes use 1 modulo 6 starting at 7. -/
def pairIndex (a b : Nat) := (a + b) * (a + b) + a

private theorem grows {a b c d : Nat} (lt : a + b < c + d) :
    pairIndex a b < pairIndex c d := by
  have le := Nat.mul_le_mul lt lt
  simp only [Nat.succ_mul, Nat.mul_succ] at le
  unfold pairIndex
  omega

theorem pairIndex_injective {a b c d} (eq : pairIndex a b = pairIndex c d) :
    a = c /\ b = d := by
  have same : a + b = c + d := by
    have f : Not (a + b < c + d) := fun h => (Nat.ne_of_lt (grows h)) eq
    have r : Not (c + d < a + b) := fun h => (Nat.ne_of_lt (grows h)) eq.symm
    omega
  unfold pairIndex at eq
  rw [same] at eq
  omega

def extent (id n : Nat) := fact (5 + 6 * id) (natCode n)
def byteAt (id i : Nat) (v : Option UInt8) := fact (7 + 6 * pairIndex id i) (byteCode v)

def region (id : Nat) : Nat -> Bytes -> Context
  | _, [] => []
  | off, x :: xs => byteAt id off x :: region id (off + 1) xs

def block (id : Nat) : Option Bytes -> Context
  | none => []
  | some xs => extent id xs.length :: region id 0 xs

def blocks : Nat -> Heap -> Context
  | _, [] => []
  | base, x :: xs => block (base + 1) x ++ blocks (base + 1) xs

def frontier (h : Heap) : Atom := fact 0 (natCode (next h).id)
def context (h : Heap) : Context := frontier h :: blocks 0 h

theorem region_append (id i : Nat) (xs ys : Bytes) :
    region id i (xs ++ ys) = region id i xs ++ region id (i + xs.length) ys := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, region, List.length_cons, ih]
    rw [show i + 1 + xs.length = i + (xs.length + 1) by omega]

private theorem byte_key {id i k : Nat} {xs : Bytes}
    (h : Membership.mem ((region id i xs).map key) k) :
    exists j, i <= j /\ k = 7 + 6 * pairIndex id j := by
  induction xs generalizing i with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => exact .intro i (.intro (Nat.le_refl _) rfl)
    | tail _ hit =>
      let .intro j (.intro ge eq) := ih hit
      exact .intro j (.intro (by omega) eq)

theorem unique_region (id i : Nat) (xs : Bytes) : Unique (region id i xs) := by
  induction xs generalizing i with
  | nil => exact .nil
  | cons x xs ih =>
    apply List.nodup_cons.mpr
    refine .intro ?_ (ih _)
    intro h
    let .intro j (.intro ge eq) := byte_key (id := id) (i := i + 1) (xs := xs) h
    change 7 + 6 * pairIndex id i = 7 + 6 * pairIndex id j at eq
    have same := (pairIndex_injective (show pairIndex id i = pairIndex id j by omega)).2
    omega

private def belongs (id k : Nat) :=
  k = 5 + 6 * id \/ exists j, k = 7 + 6 * pairIndex id j

private theorem block_key {id k : Nat} {xs : Option Bytes}
    (h : Membership.mem ((block id xs).map key) k) : belongs id k := by
  cases xs with
  | none => cases h
  | some xs =>
    cases h with
    | head => exact .inl rfl
    | tail _ hit =>
      let .intro j (.intro _ eq) := byte_key (id := id) (i := 0) (xs := xs) hit
      exact .inr (.intro j eq)

private theorem blocks_key {base k : Nat} {h : Heap}
    (hit : Membership.mem ((blocks base h).map key) k) :
    exists id, base < id /\ belongs id k := by
  induction h generalizing base with
  | nil => cases hit
  | cons x xs ih =>
    rw [blocks, List.map_append, List.mem_append] at hit
    cases hit with
    | inl here => exact .intro _ (.intro (Nat.lt_succ_self base) (block_key here))
    | inr there =>
      let .intro j (.intro gt eq) := ih there
      exact .intro j (.intro (by omega) eq)

private theorem unique_block (id : Nat) (x : Option Bytes) : Unique (block id x) := by
  cases x with
  | none => exact .nil
  | some xs =>
    apply List.nodup_cons.mpr
    refine .intro ?_ (unique_region _ _ _)
    intro hit
    let .intro j (.intro _ eq) := byte_key (i := 0) (xs := xs) (id := id) hit
    change 5 + 6 * id = 7 + 6 * pairIndex id j at eq
    omega

theorem unique_context (h : Heap) : Unique (context h) := by
  have all : forall base, Unique (blocks base h) := by
    intro base
    induction h generalizing base with
    | nil => exact .nil
    | cons x xs ih =>
      rw [Unique, blocks, List.map_append, List.nodup_append]
      refine .intro (unique_block _ _) (.intro (ih _) ?_)
      intro k here k' there eq
      subst k'
      have hereKey := block_key here
      let .intro id (.intro gt thereKey) := blocks_key there
      cases hereKey with
      | inl a =>
        cases thereKey with
        | inl b => omega
        | inr b => let .intro j e := b; omega
      | inr a =>
        let .intro i e := a
        cases thereKey with
        | inl b => omega
        | inr b =>
          let .intro j f := b
          have same := (pairIndex_injective
            (show pairIndex (base + 1) i = pairIndex id j by omega)).1
          omega
  apply List.nodup_cons.mpr
  refine .intro ?_ (all 0)
  intro hit
  change Membership.mem ((blocks 0 h).map key) 0 at hit
  let .intro id (.intro _ bad) := blocks_key hit
  cases bad with
  | inl eq => omega
  | inr e => let .intro j eq := e; omega

/-- The byte model leaves the RNG and stdout keys available. The
allocator key belongs exclusively to the frontier. -/
theorem service_separate (h : Heap) {k : Nat} (service : k = 1 \/ k = 2) :
    Not (Membership.mem ((context h).map key) k) := by
  intro hit
  cases List.mem_cons.mp hit with
  | inl e => change k = 0 at e; omega
  | inr rest =>
    let .intro id (.intro _ bad) := blocks_key (h := h) (base := 0) rest
    cases bad with
    | inl eq => omega
    | inr e => let .intro j eq := e; omega

/-- Key 5 is the unused extent for identity zero. The stream service
reserves it for the ordered history. All allocation identities start at one. -/
theorem history_separate (h : Heap) :
    Not (Membership.mem ((context h).map key) 5) := by
  intro hit
  cases List.mem_cons.mp hit with
  | inl e => change 5 = 0 at e; omega
  | inr rest =>
    let .intro id (.intro pos bad) := blocks_key (h := h) (base := 0) rest
    cases bad with
    | inl eq => omega
    | inr e => let .intro j eq := e; omega

end Gnosis.Language.Memory
