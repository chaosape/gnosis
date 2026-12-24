import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.FixedPoint
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Joint
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.SemanticVariance

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family
open Lucifer.Nominal.Sets
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}


namespace System

def operator (M : Scoped.SupportedModel S N) (F : System S N P) :
    Map (valuationSpace M P) (valuationSpace M P) :=
  Slot.tuple (predicateSpace M) (fun i => Map.curry ((F.body i).jointMeaning M))

theorem operatorAgreement (M : Scoped.SupportedModel S N) (F : System S N P) (p : Valuation M P) :
    @Eq (Valuation M P) ((F.operator M).toFun p) (fun i => (F.body i).meaning M p) := by
  funext K i
  apply Map.ext
  funext env
  exact (F.body i).jointAgreement M p env

theorem operatorMonotone (M : Scoped.SupportedModel S N) (F : System S N P) : Monotone M (F.operator M) := by
  intro p q h K i env r input
  change (((F.body i).jointMeaning M).toFun (p,env)).predicate.toFun r at input
  change (((F.body i).jointMeaning M).toFun (q,env)).predicate.toFun r
  rw [Template.jointAgreement, Template.agreement] at input
  rw [Template.jointAgreement, Template.agreement]
  exact (F.body i).semanticVariance M (fun _ => true) (F.positive i) h env r input

def meaning (M : Scoped.SupportedModel S N) (F : System S N P) : Valuation M P := least M (F.operator M)

theorem equation (M : Scoped.SupportedModel S N) (F : System S N P) {K} (i : Slot P K) :
    (F.body i).meaning M (F.meaning M) = F.meaning M i := by
  have fixed := leastFixed M (F.operator M) (F.operatorMonotone M)
  have component := congrArg (fun p : Valuation M P => p i) fixed
  exact (congrArg (fun p : Valuation M P => p i) (F.operatorAgreement M (F.meaning M))).symm.trans component

theorem fold (M : Scoped.SupportedModel S N) (F : System S N P) {K} (i : Slot P K)
    (env : Environment M.toModel K) (r : M.resources.pcm.Resource)
    (input : (F.body i).interp M (F.meaning M) env r) : ((F.meaning M i).toFun env).predicate.toFun r := by
  rw [<- Template.agreement, F.equation] at input
  exact input

theorem unfold (M : Scoped.SupportedModel S N) (F : System S N P) {K} (i : Slot P K)
    (env : Environment M.toModel K) (r : M.resources.pcm.Resource)
    (input : ((F.meaning M i).toFun env).predicate.toFun r) : (F.body i).interp M (F.meaning M) env r := by
  rw [<- Template.agreement, F.equation]
  exact input

/-- Every invariant component must be closed under its own body with the
    entire invariant family substituted at recursive calls. -/
theorem induction (M : Scoped.SupportedModel S N) (F : System S N P) (p : Valuation M P)
    (step : forall {K} (i : Slot P K) env r, (F.body i).interp M p env r -> ((p i).toFun env).predicate.toFun r) :
    Below M (F.meaning M) p := by
  apply leastInduction M
  intro K i env r input
  change (((F.body i).jointMeaning M).toFun (p,env)).predicate.toFun r at input
  rw [Template.jointAgreement, Template.agreement] at input
  exact step i env r input

theorem meaningMonotone (M : Scoped.SupportedModel S N) (F H : System S N P)
    (below : forall p : Valuation M P, forall {K} (i : Slot P K) env r,
      (F.body i).interp M p env r -> (H.body i).interp M p env r) : Below M (F.meaning M) (H.meaning M) := by
  apply leastMonotone M _ _ (H.operatorMonotone M)
  intro p K i env r input
  change (((F.body i).jointMeaning M).toFun (p,env)).predicate.toFun r at input
  change (((H.body i).jointMeaning M).toFun (p,env)).predicate.toFun r
  rw [Template.jointAgreement, Template.agreement] at input
  rw [Template.jointAgreement, Template.agreement]
  exact below p i env r input

end System
end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family
