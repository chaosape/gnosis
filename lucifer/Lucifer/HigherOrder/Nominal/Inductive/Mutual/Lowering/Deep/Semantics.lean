import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep.Family
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent.SourceSemantics

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep
open Lucifer.Nominal.Sets
open Nested
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Exact source reconstruction gives equality of operators at every supported
    valuation. This proof imports no object derivability or cut theorem. -/
theorem sourceOperator (M : Scoped.SupportedModel S N) (f : Kernel.Predicate.Family.System S N P) (h : check f = true) :
    (Dependent.source (plan f h).specification (plan f h).accepted).operator M = f.operator M := by
  apply Map.ext
  funext rho K i
  have left := congrArg (fun v : ResourceValuation M P => v i)
    ((Dependent.source (plan f h).specification (plan f h).accepted).operatorAgreement M rho)
  have right := congrArg (fun v : ResourceValuation M P => v i) (f.operatorAgreement M rho)
  rw [left, right, sourceBody]

theorem resultMeaning (M : Scoped.SupportedModel S N) (f : Kernel.Predicate.Family.System S N P) (h : check f = true) :
    @Eq (ResourceValuation M P) (assignmentMeaning M (result f h)) (f.meaning M) := by
  change @Eq (ResourceValuation M P) (assignmentMeaning M (Dependent.result (plan f h).specification (plan f h).accepted)) _
  rw [Dependent.resultMeaning]
  unfold Kernel.Predicate.Family.System.meaning
  rw [sourceOperator]

theorem compileMeaning (M : Scoped.SupportedModel S N) (f : Kernel.Predicate.Family.System S N P)
    (a : Assignment S N P) (compiled : compile f = some (@a)) :
    @Eq (ResourceValuation M P) (assignmentMeaning M a) (f.meaning M) := by
  let .intro h eq := (compileSome f a).mp compiled
  rw [<- eq]
  exact resultMeaning M f h

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep
