import Lucifer.Labelled.Semantics
import Lucifer.Labelled.Cut
import Lucifer.Metatheory.Completeness

namespace Lucifer.Labelled

/-- Completeness for arbitrary valuations of labels in the established
    algebraic model class. Extra constraints on valuations need a separate
    completeness theorem. -/
theorem completeness {L} {G : Context L} {C} (h : AlgebraValid G C) : Derives .full G C := by
  classical
  let labels := G.flatMap Formula.atoms ++ C.atoms
  have encoded : Lucifer.AlgebraValid (G.map (Formula.toNat (labelIndex labels)))
      (C.toNat (labelIndex labels)) := by
    intro M
    have valid := h M (fun a => M.val (labelIndex labels a))
    unfold Valid at valid
    rw [contextToNat, interpToNat] at valid
    exact valid
  have result := Derives.ofNat (Lucifer.completeness encoded) (decodeLabel labels)
  have ctx := contextRoundTrip labels G (fun A hA a ha =>
    List.mem_append.mpr (.inl (List.mem_flatMap.mpr (.intro A (.intro hA ha)))))
  have goal := C.roundTrip labels (fun a ha => List.mem_append.mpr (.inr ha))
  rw [ctx, goal] at result
  exact result

theorem valid_iff_cutFree {L} {G : Context L} {C} : AlgebraValid G C <-> Derives .free G C :=
  .intro (fun h => cutElimination (completeness h)) algebraSoundness

end Lucifer.Labelled
