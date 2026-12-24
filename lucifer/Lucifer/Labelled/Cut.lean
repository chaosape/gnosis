import Lucifer.Labelled.FiniteEncoding
import Lucifer.Metatheory.Cut

namespace Lucifer.Labelled

/-- The finite atom abstraction is faithful on the conclusion and every
    assumption. Cut elimination in the established calculus transports back
    without any semantic hypothesis or alteration of context multiplicity. -/
theorem cutElimination {L} {G : Context L} {C} (p : Derives .full G C) : Derives .free G C := by
  classical
  let labels := G.flatMap Formula.atoms ++ C.atoms
  have result := Derives.ofNat (Lucifer.cutElimination (p.toNat (labelIndex labels))) (decodeLabel labels)
  have ctx := contextRoundTrip labels G (fun A hA a ha =>
    List.mem_append.mpr (.inl (List.mem_flatMap.mpr (.intro A (.intro hA ha)))))
  have goal := C.roundTrip labels (fun a ha => List.mem_append.mpr (.inr ha))
  rw [ctx, goal] at result
  exact result

theorem cutAdmissible {L} {G D : Context L} {A C}
    (p : Derives .free G A) (q : Derives .free (A :: D) C) : Derives .free (G ++ D) C :=
  cutElimination (.cut rfl (p.ofCutFree .full) (q.ofCutFree .full))

end Lucifer.Labelled
