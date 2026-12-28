import Language.ApiCorrespondence
import Libraries.Api.HeapLaws

/-! The interpreter searches for the first matching key. SL may choose
any matching entry. Proving that keys stay unique is essential here. -/

namespace Gnosis.Language.ApiCorrespondence

open Gnosis.Libraries
open Gnosis.Libraries.Object
open ApiCode

abbrev Heap := List (Prod Nat Node)

def Keys (xs : Heap) := xs.map Prod.fst

def Good (s : ApiState) :=
  s.allocatorSound /\ (Keys s.heap).Nodup /\
    forall k, Membership.mem (Keys s.heap) k -> k < s.nextId

theorem initial : Good .initial :=
  .intro ApiState.initial_allocatorSound (by simp [ApiState.initial, Keys])

theorem nat_eq (x y : Nat) : natCode x = natCode y <-> x = y :=
  Iff.intro (fun h => natCode_injective h) (congrArg natCode)

theorem heapCons (k : Nat) (a : Node) (xs : Heap) :
    heap ((k,a) :: xs) = .fork (.fork (natCode k) (node a)) (heap xs) := rfl

theorem lookup (xs : Heap) (k : Nat) (v : Data) :
    Api.Holds Services.program Services.lookupSlot (Services.triple (heap xs) (natCode k) v) <->
      exists n, Membership.mem xs (k, n) /\ v = node n := by
  induction xs with
  | nil => rw [Services.lookup_rule]; simp [heap, list]
  | cons x xs ih =>
    cases x with
    | mk id n =>
      rw [Services.lookup_rule, heapCons]
      simp [nat_eq, and_assoc, ih, or_and_right, exists_or, eq_comm]

inductive Change where
  | putValue (v : Int32)
  | putNext (p : Ptr)
  | remove

namespace Change

def run (c : Change) (k : Nat) (xs : Heap) : Option Heap :=
  match c with
  | .putValue v => apiUpdateNode k (fun n => match n with
    | .raw => some (.value v)
    | _ => none) xs
  | .putNext p => apiUpdateNode k (fun n => match n with
    | .value v => some (.ready v p)
    | _ => none) xs
  | .remove => apiRemoveNode k xs

def relation (c : Change) (k : Nat) (xs : Heap) (b : Data) :=
  match c with
  | .putValue v => Api.Holds Services.program Services.updateValueSlot
      (Services.quad (heap xs) (natCode k) (int32 v) b)
  | .putNext p => Api.Holds Services.program Services.updateNextSlot
      (Services.quad (heap xs) (natCode k) (ptr p) b)
  | .remove => Api.Holds Services.program Services.removeSlot
      (Services.triple (heap xs) (natCode k) b)

theorem empty (c : Change) (k : Nat) (b : Data) : Not (c.relation k [] b) := by
  cases c <;> simp only [relation] <;>
    first | rw [Services.updateValue_rule] | rw [Services.updateNext_rule] |
      rw [Services.remove_rule]
  all_goals simp [heap, list]

theorem cons (c : Change) (k id : Nat) (a : Node) (xs : Heap) (b : Data) :
    c.relation k ((id,a) :: xs) b <->
      (id = k /\ exists ys, c.run k ((id,a) :: xs) = some ys /\ b = heap ys) \/
      exists tail, b = .fork (.fork (natCode id) (node a)) tail /\ c.relation k xs tail := by
  cases c <;> simp only [relation] <;>
    first | rw [Services.updateValue_rule] | rw [Services.updateNext_rule] |
      rw [Services.remove_rule]
  all_goals
    by_cases eq : id = k
    . subst id
      cases a <;> simp [heapCons, node, run, apiUpdateNode, apiRemoveNode, and_assoc, eq_comm]
    . simp [heapCons, nat_eq, eq, and_assoc]

theorem present {c : Change} {k : Nat} {xs : Heap} {b : Data}
    (h : c.relation k xs b) : Membership.mem (Keys xs) k := by
  induction xs generalizing b with
  | nil => exact False.elim (c.empty k b h)
  | cons x xs ih =>
    cases x
    cases (cons ..).mp h with
    | inl eq => rw [<- eq.1]; exact .head _
    | inr sub =>
      let .intro tail ok := sub
      exact .tail _ (ih ok.2)

theorem skip (c : Change) {k id : Nat} (a : Node) (xs : Heap) (ne : Not (id = k)) :
    c.run k ((id,a) :: xs) = (c.run k xs).map (fun ys => (id,a) :: ys) := by
  cases c <;> simp [run, apiUpdateNode, apiRemoveNode, ne] <;> split <;> simp_all

theorem exactResult (c : Change) (k : Nat) (xs : Heap) (b : Data)
    (unique : (Keys xs).Nodup) :
    c.relation k xs b <-> exists ys, c.run k xs = some ys /\ b = heap ys := by
  induction xs generalizing b with
  | nil =>
    rw [iff_false_intro (c.empty k b)]
    cases c <;> simp [run, apiUpdateNode, apiRemoveNode]
  | cons x xs ih =>
    cases x with
    | mk id n =>
      have nodup := List.nodup_cons.mp unique
      rw [cons]
      by_cases eq : id = k
      . subst id
        exact Iff.intro (fun h => h.elim And.right (fun h => by
          let .intro _ ok := h
          exact False.elim (nodup.1 (present ok.2)))) (fun h => .inl (.intro rfl h))
      . rw [c.skip n xs eq]
        simp only [eq, ih _ nodup.2]
        cases c.run k xs <;> simp [heapCons]

theorem keys {c : Change} {k : Nat} {xs ys : Heap} (h : c.run k xs = some ys) :
    (Keys ys).Sublist (Keys xs) := by
  induction xs generalizing ys with
  | nil => cases c <;> cases h
  | cons x xs ih =>
    cases x with
    | mk id n =>
      by_cases eq : id = k
      . subst id
        cases c <;> cases n <;> simp [run, apiUpdateNode, apiRemoveNode] at h <;>
          subst ys <;> simp [Keys]
      . rw [skip _ _ _ eq] at h
        let .intro tail (.intro ok same) := Option.map_eq_some_iff.mp h
        subst ys
        exact (ih ok).cons_cons _

end Change
private theorem changed {s : ApiState} {xs : Heap} (inv : Good s)
    (le : (Keys xs).Sublist (Keys s.heap)) : Good { s with heap := xs } :=
  .intro inv.1 (.intro (inv.2.1.sublist le) (fun k hk => inv.2.2 k (le.subset hk)))

theorem preserves {s t : ApiState} {e : Event} (h : ApiStep s e t) (inv : Good s) :
    Good t := by
  have alloc := h.preservesAllocatorSound inv.1
  cases h with
  | allocSuccess p eq _ _ =>
    refine .intro alloc (.intro (List.nodup_cons.mpr (.intro ?_ inv.2.1)) ?_)
    . intro clash
      exact Nat.lt_irrefl _ (by have less := inv.2.2 p.id clash; rw [eq] at less; exact less : s.nextId < s.nextId)
    . intro k member
      cases member with
      | head => simp [eq]
      | tail _ rest => exact Nat.lt_succ_of_lt (inv.2.2 k rest)
  | storeValue p v _ h =>
    exact changed inv (Change.keys (c := .putValue v) (k := p.id) h)
  | storeNext p n _ h =>
    exact changed inv (Change.keys (c := .putNext n) (k := p.id) h)
  | release p _ h => exact changed inv (Change.keys (c := .remove) (k := p.id) h)
  | _ => exact .intro alloc inv.2

theorem lookupExact (xs : Heap) (k : Nat) (v : Data) (inv : (Keys xs).Nodup) :
    Api.Holds Services.program Services.lookupSlot (Services.triple (heap xs) (natCode k) v) <->
      exists id n, xs.find? (fun entry => entry.1 == k) = some (id,n) /\ v = node n := by
  rw [lookup]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | mk id a =>
      have nodup := List.nodup_cons.mp inv
      by_cases eq : id = k
      . subst id
        have no : forall n, Not (Membership.mem xs (k,n)) :=
          fun n m => nodup.1 (List.mem_map.mpr (.intro (k,n) (.intro m rfl)))
        simp [List.find?, no, and_assoc]
      . simp [List.find?, beq_eq_false_iff_ne.mpr eq, Ne.symm eq, ih nodup.2]

end Gnosis.Language.ApiCorrespondence
