import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Action

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
variable {S : Signature} {N : List (Ty S.arity)} {P Q G H} {h : History S N P G} {k : History S N Q H}

theorem Action.applyTensor (m : Action h k) (a b : Formula S N P G) :
    m.apply (.tensor a b) = .tensor (m.apply a) (m.apply b) := rfl

theorem Action.applyLolli (m : Action h k) (a b : Formula S N P G) :
    m.apply (.lolli a b) = .lolli (m.apply a) (m.apply b) := rfl

theorem Action.applyConj (m : Action h k) (a b : Formula S N P G) :
    m.apply (.conj a b) = .conj (m.apply a) (m.apply b) := rfl

theorem Action.applyPlus (m : Action h k) (a b : Formula S N P G) :
    m.apply (.plus a b) = .plus (m.apply a) (m.apply b) := rfl

theorem Action.applyBang (m : Action h k) (a : Formula S N P G) : m.apply (.bang a) = .bang (m.apply a) := rfl

theorem Action.applyOne (m : Action h k) : m.apply (.fixed .one) = .fixed .one := rfl
theorem Action.applyTop (m : Action h k) : m.apply (.fixed .top) = .fixed .top := rfl
theorem Action.applyZero (m : Action h k) : m.apply (.fixed .zero) = .fixed .zero := rfl

theorem Action.contextAppend (m : Action h k) (g d : Context S N P G) : m.context (g ++ d) = m.context g ++ m.context d := List.map_append

theorem Action.contextCons (m : Action h k) (a : Formula S N P G) (g : Context S N P G) :
    m.context (a :: g) = m.apply a :: m.context g := rfl

theorem Action.contextNil (m : Action h k) : m.context [] = [] := rfl

theorem Action.reusable (m : Action h k) {g : Context S N P G} (r : Reusable g) : Reusable (m.context g) := by
  intro a member
  let .intro b (.intro hb eq) := List.mem_map.mp member
  cases r b hb with
  | inl boxed =>
    let .intro c hc := boxed
    subst b
    exact Or.inl (.intro (m.apply c) eq.symm)
  | inr pure =>
    let .intro f hf := pure
    subst b
    refine Or.inr (.intro (f.substitute m.terms) ?_)
    rw [<- eq]
    simp only [Action.apply, Formula.factSubstitute, Formula.factReplace]

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
