import Libraries

namespace Gnosis.Libraries.Tests
open Object Api
open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested.Slots
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified

private def succeed : Api.Program [[U]] where
  body := fun _ => .yes

private def fail : Api.Program [[U]] where
  body := fun _ => .no

-- The two slots have the same argument type but distinct meanings.
example (d : Data) : Api.Provable (succeed.link fail) (left [[U]] .here) d :=
  (linkLeft succeed fail .here d).mpr (forward .yes)

example (d : Data) : Not (Api.Provable (succeed.link fail) (right [[U]] .here) d) := by
  intro h
  have bad : Run fail (single d) .no := inverse ((linkRight succeed fail .here d).mp h)
  cases bad

-- Recursion alone cannot justify a successful answer.
private def loop : Api.Program [[U]] where
  body := fun _ => .call .here .leaf

private theorem noRun {G : Scope} {r : Inputs G} {a : Body [[U]] G}
    (h : Run loop r a) : Not (a = .call .here .leaf) := by
  induction h with
  | call _ ih => exact fun _ => ih rfl
  | _ => intro bad; cases bad

example (d : Data) : Not (Api.Provable loop .here d) :=
  fun h => noRun (inverse h) rfl

private def cell : Store Nat Data := fun _ => some .leaf

example : Not (Derives .full .empty [token 0] (.tensor (token 0) (token 0))) :=
  Store.noCopy (x := cell) (k := 1) (v := .leaf) rfl .full 0

example : Not (Derives .full .empty [token 0] (.fixed .one)) :=
  Store.noDiscard (x := cell) (k := 1) (v := .leaf) rfl .full 0

example : Not ((Store.world cell).denotes (.tensor
    (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.call
      succeed.equations .here (unarySubstitution (Object.quote .leaf)))
    (.tensor (token 0) (token 1))) cell) := by
  intro h
  have clash := ((Store.world cell).withClaims succeed .here .leaf 0 1 cell).mp h
  exact Store.exclusive (x := cell) (y := cell) (k := 1) (v := .leaf) (w := .leaf)
    rfl rfl clash.2

end Gnosis.Libraries.Tests
