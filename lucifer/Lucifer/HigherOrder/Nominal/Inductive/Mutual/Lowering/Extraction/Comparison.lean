import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction.Rules

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction
open Kernel.Predicate (Slot)
open Nested
open Equational
variable {S : Signature} {N : List (Ty S.arity)} {P Q R : List (List (Ty S.arity))}

/-- Source refinement is checked at every invariant assignment. The target
    fixed point is then a valid source invariant, with no semantic premise. -/
theorem refinement (s : Specification S N P Q) (h : check s = true)
    (t : Specification S N P R) (k : check t = true)
    (step : forall (rho : Assignment S N P) {K} (i : Slot P K), CutFree (parameterWorld K)
      [Template.instantiate rho ((source s h).body i)] (Template.instantiate rho ((source t k).body i))) :
    Entails (result s h) (result t k) :=
  sourceInduction s h (result t k) (fun i => compose (step (result t k) i) (sourceFold t k i))

/-- Local signatures, numbers of extracted binders and declaration orders
    may differ. Equal expanded source equations imply cut-free equivalence. -/
theorem equivalent (s : Specification S N P Q) (h : check s = true)
    (t : Specification S N P R) (k : check t = true)
    (same : forall {K} (i : Slot P K), (source s h).body i = (source t k).body i) :
    Entails (result s h) (result t k) /\ Entails (result t k) (result s h) := by
  constructor
  . apply refinement s h t k
    intro rho K i
    rw [same]
    exact .id
  . apply refinement t k s h
    intro rho K i
    rw [same]
    exact .id

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction
