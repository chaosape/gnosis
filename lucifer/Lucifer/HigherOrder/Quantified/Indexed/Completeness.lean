import Lucifer.HigherOrder.Quantified.Indexed.Soundness
import Lucifer.HigherOrder.Quantified.Indexed.Canonical
import Lucifer.HigherOrder.Quantified.Cut

namespace Lucifer.HigherOrder.Quantified.Indexed

variable {S : Signature} {p : Ty S.arity}
namespace Canonical

theorem truth {G} (A : Formula S p G) : (doctrine (S := S) (p := p)).interp A = denote A := by
  induction A with
  | atom | one | top | zero => rfl
  | tensor _ _ ih jh | lolli _ _ ih jh | conj _ _ ih jh | plus _ _ ih jh =>
    simp only [Doctrine.interp, ih, jh]; rfl
  | bang _ ih | all _ _ ih | ex _ _ ih => simp only [Doctrine.interp, ih]; rfl

private def pack {G} : Context S p G -> Formula S p G
  | [] => .one
  | a :: d => .tensor a (pack d)

private theorem packProof {G} (D : Context S p G) : Provable D (pack D) := by
  induction D with
  | nil => exact .oneR
  | cons a d ih => exact .tensorR (Gamma := [a]) (Delta := d) .id ih

private theorem contextTruth {G} (D : Context S p G) : (doctrine (S := S) (p := p)).context D = denote (pack D) := by
  induction D with
  | nil => rfl
  | cons a d ih => rw [Doctrine.context, truth, ih]; rfl

theorem reflects {G} {D : Context S p G} {A} (v : (doctrine (S := S) (p := p)).Valid D A) : Provable D A := by
  unfold Doctrine.Valid at v
  rw [contextTruth, truth] at v
  exact compose (packProof D) v

end Canonical

/-- Completeness for term-indexed linear hyperdoctrines on the given signature. -/
theorem completeness {G} {D : Context S p G} {A : Formula S p G} (v : Valid D A) : Provable D A :=
  Canonical.reflects (v Canonical.doctrine)

theorem valid_iff_provable {G} {D : Context S p G} {A : Formula S p G} : Valid D A <-> Provable D A :=
  .intro completeness soundness

theorem valid_iff_cutFree {G} {D : Context S p G} {A : Formula S p G} : Valid D A <-> CutFree D A :=
  .intro (fun v => cutElimination (completeness v)) soundness

theorem countermodel {G} {D : Context S p G} {A} (h : Not (Provable D A)) :
    Not ((Canonical.doctrine (S := S) (p := p)).Valid D A) := fun v => h (Canonical.reflects v)

end Lucifer.HigherOrder.Quantified.Indexed
