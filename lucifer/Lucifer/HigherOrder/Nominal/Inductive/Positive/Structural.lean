import Lucifer.HigherOrder.Nominal.Inductive.Positive.Derivation

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
variable {S : Signature} {N G : List (Ty S.arity)}

namespace Reusable

theorem nil : Reusable ([] : Context S N G) := fun _ h => nomatch h

theorem tail {a : Formula S N G} {g} (h : Reusable (a :: g)) : Reusable g :=
  fun b hb => h b (.tail _ hb)

theorem cons {a : Formula S N G} {g} (h : Reusable g) : Reusable (.bang a :: g) := by
  intro b hb
  cases hb with
  | head => exact .intro a rfl
  | tail _ hb => exact h b hb

theorem append {g d : Context S N G} (h : Reusable g) (k : Reusable d) : Reusable (g ++ d) :=
  fun a ha => (List.mem_append.mp ha).elim (h a) (k a)
end Reusable

namespace Derives
variable {m : Mode} {w : Equational.World S N G}

theorem weakenMany {g d c} (r : Reusable g) (h : Derives m w d c) : Derives m w (g ++ d) c := by
  induction g with
  | nil => exact h
  | cons a g ih =>
    let .intro b hb := r a (.head _)
    subst a
    exact .weaken (ih r.tail)

theorem contractMany {g d c} (r : Reusable g) (h : Derives m w (g ++ g ++ d) c) :
    Derives m w (g ++ d) c := by
  induction g generalizing d with
  | nil => exact h
  | cons a g ih =>
    let .intro b hb := r a (.head _)
    subst a
    have h' : Derives m w (Formula.bang b :: (g ++ g ++ d)) c :=
      .contract (.exchange (by
        simpa only [List.cons_append, List.append_assoc] using
          List.Perm.cons (Formula.bang b)
            (show (g ++ Formula.bang b :: (g ++ d)).Perm
              (Formula.bang b :: (g ++ (g ++ d))) from List.perm_middle)) h)
    have h'' : Derives m w (g ++ g ++ (Formula.bang b :: d)) c :=
      .exchange List.perm_middle.symm h'
    exact .exchange List.perm_middle (ih r.tail h'')
end Derives
end Lucifer.HigherOrder.Nominal.Inductive.Positive
