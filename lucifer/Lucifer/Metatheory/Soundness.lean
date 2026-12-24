import Lucifer.Metatheory.AlgebraSoundness
import Lucifer.Semantics
import Lucifer.Semantics.ResourceAlgebra

namespace Lucifer

/-- Stable predicates form one algebra for each resource model. -/
theorem algebraToResource {G C} (v : AlgebraValid G C) : Valid G C :=
  fun M => (M.asAlgebra_valid G C).mp (v M.asAlgebra)

/-- Soundness for either calculus, including the primitive cut rule. -/
theorem resourceSoundness {m G C} (d : Derives m G C) : Valid G C :=
  algebraToResource (algebraSoundness d)

/-- Exact partial models are the special case with no non-unit discards. -/
theorem partialSoundness {m G C} (d : Derives m G C) (M : PartialModel) : M.Valid G C :=
  (M.asResource_valid G C).mp (resourceSoundness d M.asResource)

/-- Total-model soundness is the special case where every pair composes. -/
theorem soundness {m G C} (d : Derives m G C) (M : Model) : M.Valid G C :=
  (M.toPartial_valid G C).mp (partialSoundness d M.toPartial)

end Lucifer
