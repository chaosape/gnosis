import Logic.Reasoning.Adequacy.Quantified.Basics
import Logic.Reasoning.Specification.Indexed.Lookup

namespace Logic.Reasoning.Adequacy.Quantified.Lookup
open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
open Specification.Indexed
open BinderTrial (Bits)
open Specification.Indexed.Lookup
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)

variable {a : Nat -> Nat} {X : Type} [Codec X] [DecidableEq X]

theorem variableAtRecover {g i s : Bits} (h : Entry g i s) (G : List (Ty a)) (e : g = data G) :
    exists t : Ty a, exists v : Logic.HigherOrder.Var G t, s = data t /\ i = data v := by
  induction h generalizing G with
  | head =>
    cases Basics.uncons e; rename_i t ht
    cases ht; rename_i us k
    rw [k.1]
    exact Exists.intro t (Exists.intro .here (And.intro k.2.1 rfl))
  | tail _ _ ih =>
    cases Basics.uncons e; rename_i t ht
    cases ht; rename_i us k
    cases ih us k.2.2; rename_i a ha
    cases ha; rename_i v hv
    rw [k.1, hv.2]
    exact Exists.intro a (Exists.intro (.there v) (And.intro hv.1 rfl))

theorem variableAt_iff {m : RMode} {G : List (Ty a)} {i s : Bits} :
    Higher.Derives m [] (position (data G) i s) <->
      exists t : Ty a, exists v : Logic.HigherOrder.Var G t, s = data t /\ i = data v := by
  rw [entry_iff]
  constructor
  next => exact fun h => variableAtRecover h G rfl
  next =>
    intro h
    cases h; rename_i t ht
    cases ht; rename_i v hv
    rw [hv.1, hv.2]
    clear hv
    induction v with
    | here => exact .head _ _
    | there _ ih => exact .tail _ ih

theorem slotRecover {g i s : Bits} (h : Entry g i s) (P : List (X)) (e : g = data P) :
    exists t : X, exists v : Slot P t, s = data t /\ i = data v := by
  induction h generalizing P with
  | head =>
    cases Basics.uncons e; rename_i t ht
    cases ht; rename_i us k
    rw [k.1]
    exact Exists.intro t (Exists.intro .here (And.intro k.2.1 rfl))
  | tail _ _ ih =>
    cases Basics.uncons e; rename_i t ht
    cases ht; rename_i us k
    cases ih us k.2.2; rename_i a ha
    cases ha; rename_i v hv
    rw [k.1, hv.2]
    exact Exists.intro a (Exists.intro (.there v) (And.intro hv.1 rfl))

theorem slot_iff {m : RMode} {P : List (X)} {i s : Bits} :
    Higher.Derives m [] (position (data P) i s) <->
      exists t : X, exists v : Slot P t, s = data t /\ i = data v := by
  rw [entry_iff]
  constructor
  next => exact fun h => slotRecover h P rfl
  next =>
    intro h
    cases h; rename_i t ht
    cases ht; rename_i v hv
    rw [hv.1, hv.2]
    clear hv
    induction v with
    | here => exact .head _ _
    | there _ ih => exact .tail _ ih

end Logic.Reasoning.Adequacy.Quantified.Lookup
