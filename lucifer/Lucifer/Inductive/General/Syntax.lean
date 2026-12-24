import Lucifer.Syntax

/-! Positive fixed-point formulas. A body has one recursive parameter.
    Nested fixed points are closed with respect to that parameter. -/
namespace Lucifer.Inductive.General

mutual
  inductive Formula where
    | atom (n : Nat)
    | one | top | zero
    | tensor (a b : Formula)
    | lolli (a b : Formula)
    | conj (a b : Formula)
    | plus (a b : Formula)
    | bang (a : Formula)
    | mu (body : Body)
  inductive Body where
    | recur
    | fixed (a : Formula)
    | tensor (a b : Body)
    | lolli (domain : Formula) (codomain : Body)
    | conj (a b : Body)
    | plus (a b : Body)
    | bang (a : Body)
end

abbrev Context := List Formula

def Body.fill (a : Body) (p : Formula) : Formula :=
  match a with
  | .recur => p
  | .fixed q => q
  | .tensor b c => .tensor (b.fill p) (c.fill p)
  | .lolli b c => .lolli b (c.fill p)
  | .conj b c => .conj (b.fill p) (c.fill p)
  | .plus b c => .plus (b.fill p) (c.fill p)
  | .bang b => .bang (b.fill p)

def Reusable (g : Context) : Prop := forall a, List.Mem a g -> Exists fun b => a = .bang b

namespace Reusable

theorem nil : Reusable [] := by intro a h; cases h
theorem cons {a g} (h : Reusable g) : Reusable (.bang a :: g) := by
  intro b hb
  cases hb with
  | head => exact .intro a rfl
  | tail _ hb => exact h b hb

theorem tail {a g} (h : Reusable (a :: g)) : Reusable g :=
  fun b hb => h b (.tail _ hb)

theorem append {g d} (h : Reusable g) (k : Reusable d) : Reusable (g ++ d) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (h a) (k a)

end Reusable

/-- The old propositional language embeds without changing its connectives. -/
def Formula.embed : Lucifer.Formula -> Formula
  | .atom n => .atom n
  | .one => .one
  | .top => .top
  | .zero => .zero
  | .tensor a b => .tensor (embed a) (embed b)
  | .lolli a b => .lolli (embed a) (embed b)
  | .conj a b => .conj (embed a) (embed b)
  | .plus a b => .plus (embed a) (embed b)
  | .bang a => .bang (embed a)

end Lucifer.Inductive.General
