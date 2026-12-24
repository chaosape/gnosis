import Lucifer.Inductive.General.Derivation

namespace Lucifer.Inductive.General

namespace Derives
variable {m : Mode}

theorem swapBlocks {g d e c} (h : Derives m (g ++ d ++ e) c) :
    Derives m (d ++ g ++ e) c :=
  .exchange ((List.perm_append_comm).append_right e) h

theorem weakenMany {g d c} (r : Reusable g) (h : Derives m d c) :
    Derives m (g ++ d) c := by
  induction g with
  | nil => exact h
  | cons a g ih =>
    let .intro b hb := r a (.head _)
    subst a
    exact .weaken (ih r.tail)

theorem contractMany {g d c} (r : Reusable g) (h : Derives m (g ++ g ++ d) c) :
    Derives m (g ++ d) c := by
  induction g generalizing d with
  | nil => exact h
  | cons a g ih =>
    let .intro b hb := r a (.head _)
    subst a
    have h' : Derives m (Formula.bang b :: (g ++ g ++ d)) c :=
      .contract (.exchange (by
        simpa only [List.cons_append, List.append_assoc] using
          List.Perm.cons (Formula.bang b)
            (show (g ++ Formula.bang b :: (g ++ d)).Perm
              (Formula.bang b :: (g ++ (g ++ d))) from List.perm_middle)) h)
    have h'' : Derives m (g ++ g ++ (Formula.bang b :: d)) c :=
      .exchange List.perm_middle.symm h'
    exact .exchange List.perm_middle (ih r.tail h'')

end Derives

/-- Positivity transports proofs without importing cut admissibility. -/
theorem Body.mapProof (b : Body) {m : Mode} {p q : Formula}
    (h : Derives m [p] q) : Derives m [b.fill p] (b.fill q) := by
  cases b with
  | recur => exact h
  | fixed => exact .id
  | tensor a b => exact .tensorL (.tensorR (a.mapProof h) (b.mapProof h))
  | conj a b => exact .withR (.withL1 (a.mapProof h)) (.withL2 (b.mapProof h))
  | plus a b => exact .plusL (.plusR1 (a.mapProof h)) (.plusR2 (b.mapProof h))
  | lolli a b =>
    exact .lolliR (.exchange (List.Perm.swap _ _ []) (.lolliL .id (b.mapProof h)))
  | bang b => exact .promote (Reusable.cons Reusable.nil) (.derelict (b.mapProof h))
termination_by structural b

end Lucifer.Inductive.General
