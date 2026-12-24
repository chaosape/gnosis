/-! Propositional intuitionistic linear logic with the exponential. -/
namespace Lucifer

inductive Formula where
  | atom (index : Nat)
  | one
  | tensor (left right : Formula)
  | lolli (domain codomain : Formula)
  | conj (left right : Formula)
  | plus (left right : Formula)
  | top
  | zero
  | bang (body : Formula)
  deriving Repr, DecidableEq

namespace Formula
scoped prefix:max "!" => Formula.bang
scoped infixr:70 " ** " => Formula.tensor
scoped infixr:66 " & " => Formula.conj
-- Reuse Lean's + parser and leave arithmetic on natural numbers unchanged.
scoped instance : Add Formula := .mk Formula.plus
scoped infixr:60 " -o " => Formula.lolli
end Formula

/-- Occurrences matter, order is mediated by the exchange rule. -/
abbrev Context := List Formula

/-- Promotion is available exactly when every assumption has an outer bang. -/
def Reusable (G : Context) : Prop :=
  forall {B}, List.Mem B G -> Exists fun A => B = Formula.bang A

namespace Reusable
variable {G D : Context}

theorem nil : Reusable [] := fun {_} h => nomatch h

theorem cons {A : Formula} (g : Reusable G) : Reusable (Formula.bang A :: G) := by
  intro B h
  cases h with
  | head => exact .intro A rfl
  | tail _ h => exact g h

theorem tail {A : Formula} (g : Reusable (A :: G)) : Reusable G :=
  fun {_} h => g (.tail _ h)

theorem append (g : Reusable G) (d : Reusable D) : Reusable (G ++ D) := by
  intro B h
  exact (List.mem_append.mp h).elim (fun p => g p) (fun p => d p)

end Reusable

end Lucifer
