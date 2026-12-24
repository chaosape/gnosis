import Lucifer.Metatheory.AlgebraSoundness
import Lucifer.Metatheory.Lindenbaum
import Lucifer.Metatheory.Cut

namespace Lucifer
open Formula

namespace Lindenbaum

/-- The valuation on atoms extends to the quotient map on all formulas. -/
theorem truth (A : Formula) : model.interp A = denote A := by
  induction A with
  | atom | one | top | zero => rfl
  | bang _ ih => rw [AlgebraModel.interp, ih]; rfl
  | tensor _ _ ih1 ih2 | lolli _ _ ih1 ih2 | conj _ _ ih1 ih2 | plus _ _ ih1 ih2 =>
    simp only [AlgebraModel.interp, ih1, ih2] <;> rfl

/-- Fold the entire list, retaining even repeated assumptions. -/
private def pack : Context -> Formula
  | [] => one
  | A :: G => A ** pack G

private theorem contextTruth (G : Context) : model.context G = denote (pack G) := by
  induction G with
  | nil => rfl
  | cons A G ih => rw [AlgebraModel.context, truth, ih]; rfl

private theorem packProof (G : Context) : Provable G (pack G) := by
  induction G with
  | nil => exact .oneR
  | cons A G ih => exact .tensorR (G := [A]) (D := G) .id ih

/-- The canonical model reflects derivability, even for empty contexts. -/
theorem reflects {G C} (h : model.Valid G C) : Provable G C := by
  unfold AlgebraModel.Valid at h
  rw [contextTruth, truth] at h
  change Provable [pack G] C at h
  simpa only [List.append_nil] using Derives.cut (D := []) rfl (packProof G) h

end Lindenbaum

/-- Completeness for all bounded commutative residuated lattices equipped
    with a linear exponential, for this propositional syntax. -/
theorem completeness {G C} (v : AlgebraValid G C) : Provable G C :=
  Lindenbaum.reflects (v Lindenbaum.model)

theorem algebraValid_iff_provable {G C} : AlgebraValid G C <-> Provable G C :=
  .intro completeness algebraSoundness

theorem algebraValid_iff_cutFree {G C} : AlgebraValid G C <-> CutFree G C :=
  .intro (fun v => cutElimination (completeness v)) algebraSoundness

/-- One specified algebra and valuation refute every underivable sequent. -/
theorem countermodel {G C} (h : Not (Provable G C)) :
    Not (Lindenbaum.model.Valid G C) :=
  fun v => h (Lindenbaum.reflects v)

end Lucifer
