import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep.Rules
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep.Coverage
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic.Rules

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep
open Nested
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

/-- Compiler upgrades preserve both directions of source derivability. -/
theorem automaticEquivalent (f : Kernel.Predicate.Family.System S N P) (h : Automatic.check f = true) :
    Entails (result f (automaticFamilySupported f h)) (Automatic.result f h) /\
      Entails (Automatic.result f h) (result f (automaticFamilySupported f h)) :=
  .intro (sourceInduction f _ _ (Automatic.sourceFold f h))
    (Automatic.sourceInduction f h _ (sourceFold f _))

/-- A manually arranged dependency chain and its automatically compiled source
    have the same source-level leastness, even if local coordinates differ. -/
theorem manualEquivalent (s : Dependent.Specification S N P Q) (h : Dependent.check s = true)
    (ok : check (Dependent.source s h) = true) :
    Entails (result (Dependent.source s h) ok) (Dependent.result s h) /\
      Entails (Dependent.result s h) (result (Dependent.source s h) ok) :=
  .intro (sourceInduction _ ok _ (Dependent.sourceFold s h))
    (Dependent.sourceInduction s h _ (sourceFold _ ok))

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep
