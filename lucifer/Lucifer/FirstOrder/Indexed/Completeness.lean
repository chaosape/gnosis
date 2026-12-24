import Lucifer.FirstOrder.Indexed.Soundness
import Lucifer.FirstOrder.Indexed.Canonical
import Lucifer.FirstOrder.Cut

namespace Lucifer.FirstOrder.Indexed
namespace Canonical

theorem truth {G} (A : Formula G) : doctrine.interp A = denote A := by
  induction A with
  | atom | one | top | zero => rfl
  | tensor _ _ ih jh | lolli _ _ ih jh | conj _ _ ih jh | plus _ _ ih jh =>
    simp only [Doctrine.interp, ih, jh]; rfl
  | bang _ ih | all _ _ ih | ex _ _ ih => simp only [Doctrine.interp, ih]; rfl

private def pack {G} : Context G -> Formula G
  | [] => .one
  | a :: d => .tensor a (pack d)

private theorem packProof {G} (D : Context G) : Provable D (pack D) := by
  induction D with
  | nil => exact .oneR
  | cons a d ih => exact .tensorR (Gamma := [a]) (Delta := d) .id ih

private theorem contextTruth {G} (D : Context G) : doctrine.context D = denote (pack D) := by
  induction D with
  | nil => rfl
  | cons a d ih => rw [Doctrine.context, truth, ih]; rfl

theorem reflects {G} {D : Context G} {A} (v : doctrine.Valid D A) : Provable D A := by
  unfold Doctrine.Valid at v
  rw [contextTruth, truth] at v
  exact compose (packProof D) v

end Canonical

/-- Completeness for term-indexed linear hyperdoctrines on the given signature. -/
theorem completeness {G} {D : Context G} {A} (v : Valid D A) : Provable D A :=
  Canonical.reflects (v Canonical.doctrine)

theorem valid_iff_provable {G} {D : Context G} {A} : Valid D A <-> Provable D A :=
  .intro completeness soundness

theorem valid_iff_cutFree {G} {D : Context G} {A} : Valid D A <-> CutFree D A :=
  .intro (fun v => cutElimination (completeness v)) soundness

theorem countermodel {G} {D : Context G} {A} (h : Not (Provable D A)) :
    Not (Canonical.doctrine.Valid D A) := fun v => h (Canonical.reflects v)

end Lucifer.FirstOrder.Indexed
