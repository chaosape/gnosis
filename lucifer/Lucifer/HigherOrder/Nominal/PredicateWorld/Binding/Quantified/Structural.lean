import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.ActionLaws

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
variable {S : Signature} {N G : List (Ty S.arity)} {P : List (List (Ty S.arity))}

namespace Reusable

theorem nil : Reusable ([] : Context S N P G) := fun _ h => nomatch h

theorem tail {a : Formula S N P G} {g} (h : Reusable (a :: g)) : Reusable g :=
  fun b hb => h b (.tail _ hb)

theorem cons {a : Formula S N P G} {g} (h : Reusable g) : Reusable (.bang a :: g) := by
  intro b hb
  cases hb with
  | head => exact Or.inl (.intro a rfl)
  | tail _ hb => exact h b hb

theorem factCons (f : Equational.Fact S N G) {g : Context S N P G} (h : Reusable g) : Reusable (.fact f :: g) := by
  intro a member
  cases member with
  | head => exact Or.inr (.intro f rfl)
  | tail _ mem => exact h a mem

theorem facts (fs : List (Equational.Fact S N G)) : Reusable (P := P) (fs.map Formula.fact) := by
  induction fs with
  | nil => exact nil
  | cons f fs ih => exact factCons f ih

theorem append {g d : Context S N P G} (h : Reusable g) (k : Reusable d) : Reusable (g ++ d) :=
  fun a ha => (List.mem_append.mp ha).elim (h a) (k a)
end Reusable

namespace Derives
variable {m : Mode} {w : History S N P G}

theorem weakenMany {g d c} (r : Reusable g) (h : Derives m w d c) : Derives m w (g ++ d) c := by
  induction g with
  | nil => exact h
  | cons a g ih =>
    cases r a (.head _) with
    | inl boxed =>
      let .intro b hb := boxed
      subst a
      exact .weaken (ih r.tail)
    | inr pure =>
      let .intro f hf := pure
      subst a
      exact .factL f (ih r.tail)

theorem contractMany {g d c} (r : Reusable g) (h : Derives m w (g ++ g ++ d) c) :
    Derives m w (g ++ d) c := by
  induction g generalizing d with
  | nil => exact h
  | cons a g ih =>
    have contraction {d : Context S N P G} {c} :
        Derives m w (a :: a :: d) c -> Derives m w (a :: d) c := by
      cases r a (.head _) with
      | inl boxed =>
        let .intro b hb := boxed
        subst a
        exact Derives.contract
      | inr pure =>
        let .intro f hf := pure
        subst a
        exact Derives.contractFact f
    have h' : Derives m w (a :: (g ++ g ++ d)) c :=
      contraction (.exchange (by
        simpa only [List.cons_append, List.append_assoc] using
          List.Perm.cons a
            (show (g ++ a :: (g ++ d)).Perm (a :: (g ++ (g ++ d))) from List.perm_middle)) h)
    have h'' : Derives m w (g ++ g ++ (a :: d)) c := .exchange List.perm_middle.symm h'
    exact .exchange List.perm_middle (ih r.tail h'')

end Derives
end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
