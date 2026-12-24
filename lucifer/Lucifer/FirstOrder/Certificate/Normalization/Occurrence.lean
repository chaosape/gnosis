import Lucifer.FirstOrder.Certificate.Equality

namespace Lucifer.FirstOrder.Certificate.Normalization.Occurrence
variable {H : List Ty} {A X : Formula H} {G D W : List (Formula H)}

/-- Select an actual occurrence by decidable equality. Unlike the logical
    occurrence lemma, the branch and residual context are executable data. -/
def cons (p : (X :: W).Perm (A :: D)) :
    Sum (PLift (X = A /\ W.Perm D))
      {T : List (Formula H) // W.Perm (A :: T) /\ (X :: T).Perm D} := by
  if eq : X = A then
    exact .inl (.up (.intro eq (by subst X; exact p.cons_inv)))
  else
    have mem : List.Mem A W := by
      have h := List.mem_cons.mp (p.mem_iff.mpr (List.mem_cons_self ..))
      exact h.resolve_left (fun h => eq h.symm)
    have q := List.perm_cons_erase mem
    have s := (q.cons X).trans (.swap A X (W.erase A))
    exact .inr (.mk (W.erase A) (.intro q (s.symm.trans p).cons_inv))

def append (p : (G ++ W).Perm (A :: D)) :
    Sum {T : List (Formula H) // G.Perm (A :: T) /\ (T ++ W).Perm D}
      {T : List (Formula H) // W.Perm (A :: T) /\ (G ++ T).Perm D} := by
  if mem : G.contains A = true then
    have q := List.perm_cons_erase (List.contains_iff_mem.mp mem)
    exact .inl (.mk (G.erase A) (.intro q ((q.append_right W).symm.trans p).cons_inv))
  else
    have h := List.mem_append.mp (p.mem_iff.mpr (List.mem_cons_self ..))
    have q := List.perm_cons_erase (h.resolve_left (fun h => mem (List.contains_iff_mem.mpr h)))
    have s := (q.append_left G).trans List.perm_middle
    exact .inr (.mk (W.erase A) (.intro q (s.symm.trans p).cons_inv))

end Lucifer.FirstOrder.Certificate.Normalization.Occurrence
