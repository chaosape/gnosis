import Logic.HigherOrder.Linear.Syntax
import Logic.Labelled.Completeness

namespace Logic.HigherOrder.Linear

/-- Arbitrary algebraic valuations of conversion classes are complete.
    This does not assert completeness for the narrower term/resource models. -/
theorem algebraValid_iff_cutFree {S G p} {V : Context S p G} {A} :
    Labelled.AlgebraValid V A <-> Derives .free V A := Labelled.valid_iff_cutFree

end Logic.HigherOrder.Linear
