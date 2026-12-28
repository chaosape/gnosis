import Logic.Reasoning.Specification.Indexed.Theory
import Logic.Reasoning.Specification.Indexed.Formation

namespace Logic.Reasoning.Specification.Indexed.Types

open Higher.Horn BinderTrial Theory Formation
open Propositional.Internal (num)

def Arity (a : Nat -> Nat) (x : Bits) :=
  exists c, x = arity (num c) (num (a c))

theorem collect (a : Nat -> Nat) {xs : List Bits} (ok : Legal (Arity a) xs) :
    exists cs : List Nat, forall y, List.Mem y xs ->
      exists c, List.Mem c cs /\ y = arity (num c) (num (a c)) := by
  induction xs with
  | nil => exact Exists.intro [] (fun _ p => nomatch p)
  | cons z zs ih =>
    cases ok z (.head zs); rename_i k e
    cases ih (fun y h => ok y (.tail _ h)); rename_i cs hs
    refine Exists.intro (k :: cs) ?_
    intro y h
    cases h with
    | head => exact Exists.intro k (And.intro (.head _) e)
    | tail _ m =>
      cases hs y m; rename_i c h
      exact Exists.intro c (And.intro (.tail _ h.1) h.2)

theorem supported (a : Nat -> Nat) (x : Bits) :
    Holds core (Arity a) x <->
      exists cs, Higher.Derives .free [] (ask (program a cs) x) := by
  constructor
  next =>
    intro h
    cases h; rename_i xs hx
    cases collect a hx.1; rename_i cs hc
    refine Exists.intro cs ((exact_iff _ _ _).mpr ?_)
    intro p k
    have l := (program_iff _ _ _).mp k
    apply sound _ hx.2
    apply (supply_iff _ _ _).mpr
    refine And.intro l.2 ?_
    intro y m
    cases hc y m; rename_i c f
    rw [f.2]
    exact l.1 c f.1
  next =>
    intro h
    cases h; rename_i cs h
    refine holds_iff.mpr ?_
    intro p k facts
    apply sound _ h
    exact (program_iff _ _ _).mpr (And.intro (fun c _ => facts _ (Exists.intro c rfl)) k)

end Logic.Reasoning.Specification.Indexed.Types
