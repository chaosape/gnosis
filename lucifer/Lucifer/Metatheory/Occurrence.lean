/-! Tracking a single occurrence through context formation, up to exchange.
    Cancelling the exposed head also preserves the multiplicity of every other
    occurrence, even when the same formula is present in both branches. -/
namespace Lucifer.Occurrence
variable {alpha : Type} {A X : alpha} {G D W : List alpha}

private theorem expose (h : List.Mem A G) : Exists fun T => G.Perm (A :: T) := by
  let .intro L (.intro R e) := List.append_of_mem h
  subst G
  exact .intro (L ++ R) List.perm_middle

theorem cons (p : (X :: W).Perm (A :: D)) :
    (X = A /\ W.Perm D) \/ Exists fun T => W.Perm (A :: T) /\ (X :: T).Perm D := by
  have mem := p.mem_iff.mpr (List.mem_cons_self ..)
  rcases List.mem_cons.mp mem with h | h
  . subst X
    exact .inl (.intro rfl p.cons_inv)
  . let .intro T q := expose h
    have s := (q.cons X).trans (.swap A X T)
    exact .inr (.intro T (.intro q (s.symm.trans p).cons_inv))

theorem append (p : (G ++ W).Perm (A :: D)) :
    (Exists fun T => G.Perm (A :: T) /\ (T ++ W).Perm D) \/
    (Exists fun T => W.Perm (A :: T) /\ (G ++ T).Perm D) := by
  have mem := p.mem_iff.mpr (List.mem_cons_self ..)
  rcases List.mem_append.mp mem with h | h
  . let .intro T q := expose h
    exact .inl (.intro T (.intro q ((q.append_right W).symm.trans p).cons_inv))
  . let .intro T q := expose h
    have s := (q.append_left G).trans List.perm_middle
    exact .inr (.intro T (.intro q (s.symm.trans p).cons_inv))

end Lucifer.Occurrence
