import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Variance

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering
open Kernel.Predicate (Slot)
open Quantified (identitySubstitution)
variable {S : Signature} {N K : List (Ty S.arity)}

/-- Positive, but not strictly positive: the outer implication's fixed
    domain would have to depend on the recursive assignment. -/
def doubleNegative : Kernel.Predicate.Template S N [K] K :=
  .lolli (.lolli (.hole .here (identitySubstitution K)) (.fixed .zero)) (.fixed .zero)

theorem doubleNegativePositive :
    (doubleNegative : Kernel.Predicate.Template S N [K] K).checkVariance (fun _ => true) true = true := rfl

theorem doubleNegativeRejected : compile (doubleNegative : Kernel.Predicate.Template S N [K] K) = none := rfl

/-- No body in the primitive grammar literally realizes this template under
    every assignment. This is a syntactic obstruction, not a semantic
    non-definability or a claim that no equivalent encoding could exist. -/
theorem noExactDoubleNegative : Not (exists b : Body S N [K] K,
    forall rho : Assignment S N [K], b.fill rho = Template.instantiate rho doubleNegative) := by
  intro all
  let .intro b exacts := all
  have h1 := exacts (fun _ => .one)
  have h0 := exacts (fun _ => .zero)
  simp only [doubleNegative, Template.instantiate, Single.embed, substituteFormula] at h1 h0
  cases b with
  | recur i args => cases h1
  | fixed a =>
    have no := h1.symm.trans h0
    cases no
  | lolli domain body =>
    have d1 := (Formula.lolli.inj h1).1
    have d0 := (Formula.lolli.inj h0).1
    cases d1.symm.trans d0
  | tensor a b | conj a b | plus a b | bang a | all s a | ex s a | nabla s allowed a => cases h1

theorem positiveNotAlwaysDirect : Not (forall (a : Kernel.Predicate.Template S N [K] K),
    a.checkVariance (fun _ => true) true = true ->
    exists b : Body S N [K] K, forall rho : Assignment S N [K], b.fill rho = Template.instantiate rho a) := by
  intro all
  exact noExactDoubleNegative (all doubleNegative doubleNegativePositive)

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering
