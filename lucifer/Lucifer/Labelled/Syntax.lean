/-! Propositional intuitionistic linear logic over arbitrary atom labels. -/
namespace Lucifer.Labelled

inductive Formula (Atom : Type) where
  | atom (label : Atom)
  | one
  | tensor (left right : Formula Atom)
  | lolli (domain codomain : Formula Atom)
  | conj (left right : Formula Atom)
  | plus (left right : Formula Atom)
  | top
  | zero
  | bang (body : Formula Atom)
  deriving DecidableEq

namespace Formula
scoped prefix:max "!" => Formula.bang
scoped infixr:70 " ** " => Formula.tensor
scoped infixr:66 " & " => Formula.conj
-- Reuse Lean's + parser and leave arithmetic on natural numbers unchanged.
scoped instance {Atom} : Add (Formula Atom) := .mk Formula.plus
scoped infixr:60 " -o " => Formula.lolli
end Formula

/-- Occurrences matter, order is mediated by the exchange rule. -/
abbrev Context (Atom : Type) := List (Formula Atom)

/-- Promotion is available exactly when every assumption has an outer bang. -/
def Reusable {Atom} (G : Context Atom) : Prop :=
  forall {B}, List.Mem B G -> Exists fun A => B = Formula.bang A

namespace Reusable
variable {Atom : Type} {G D : Context Atom}

theorem nil : Reusable (Atom := Atom) [] := fun {_} h => nomatch h

theorem cons {A : Formula Atom} (g : Reusable G) : Reusable (Formula.bang A :: G) := by
  intro B h
  cases h with
  | head => exact .intro A rfl
  | tail _ h => exact g h

theorem tail {A : Formula Atom} (g : Reusable (A :: G)) : Reusable G :=
  fun {_} h => g (.tail _ h)

theorem append (g : Reusable G) (d : Reusable D) : Reusable (G ++ D) := by
  intro B h
  exact (List.mem_append.mp h).elim (fun p => g p) (fun p => d p)

end Reusable

end Lucifer.Labelled
