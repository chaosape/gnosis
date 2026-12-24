import Lucifer.HigherOrder.Nominal.PredicateWorld.Support

namespace Lucifer.HigherOrder.Nominal.PredicateWorld
open Lucifer.Nominal.Sets
open Inductive (predicateSpace)
open Inductive.Kernel.Predicate (Slot valuationSpace)
variable {S : Signature} {N : List (Ty S.arity)}

/-- An explicit optional model law for predicate substitution through fresh
    scopes. The older supported models require only individual finite support.
    This law bounds predicate symbols by the same declared parameters as terms. -/
def PredicateParameters (M : Scoped.SupportedModel S N) : Prop :=
  forall p, SupportedBy M.parameters (M.predicate p)

mutual
  theorem formulaSupported (M : Scoped.SupportedModel S N) (symbols : PredicateParameters M) {G}
      (a : Inductive.Positive.Formula S N G) : SupportedBy M.parameters (a.meaning M) := by
    match a with
    | .atom p args => exact (symbols p).compose (SupportedBy.tuple _ _ (fun i => SupportedBy.term M (args i)))
    | .equal t u => exact (SupportedBy.test M).compose ((SupportedBy.equal _).compose ((SupportedBy.term M t).pair (SupportedBy.term M u)))
    | .fresh s allowed n t => exact (SupportedBy.test M).compose ((SupportedBy.fresh _).compose ((SupportedBy.term M n).pair (SupportedBy.term M t)))
    | .one => exact SupportedBy.constant _ (SupportedBy.one M.action)
    | .top => exact SupportedBy.constant _ (SupportedBy.top M.action)
    | .zero => exact SupportedBy.constant _ (SupportedBy.zero M.action)
    | .tensor a b => exact (SupportedBy.tensor M.action).compose ((formulaSupported M symbols a).pair (formulaSupported M symbols b))
    | .lolli a b => exact (SupportedBy.lolli M.action).compose ((formulaSupported M symbols a).pair (formulaSupported M symbols b))
    | .conj a b => exact (SupportedBy.conj M.action).compose ((formulaSupported M symbols a).pair (formulaSupported M symbols b))
    | .plus a b => exact (SupportedBy.plus M.action).compose ((formulaSupported M symbols a).pair (formulaSupported M symbols b))
    | .bang a => exact (SupportedBy.bang M.action).compose (formulaSupported M symbols a)
    | .all s a => exact (SupportedBy.all M.action _).compose (((formulaSupported M symbols a).compose (SupportedBy.second.pair SupportedBy.first)).curry)
    | .ex s a => exact (SupportedBy.ex M.action _).compose (((formulaSupported M symbols a).compose (SupportedBy.second.pair SupportedBy.first)).curry)
    | .nabla s allowed a =>
      exact (SupportedBy.nabla M.action).compose
        (((formulaSupported M symbols a).compose (((SupportedBy.name _).compose SupportedBy.second).pair SupportedBy.first)).curry)
    | .mu b i args =>
      have hs := SupportedBy.slots (predicateSpace M) _ (fun j =>
        ((patternSupported M symbols (b j)).compose (SupportedBy.second.pair SupportedBy.first)).curry)
      exact (SupportedBy.ofFixed ((SupportedBy.project (predicateSpace M) i).value
        ((SupportedBy.least M _).value hs.fixed))).compose (SupportedBy.arguments M args)
  theorem patternSupported (M : Scoped.SupportedModel S N) (symbols : PredicateParameters M) {P G polarity}
      (a : Inductive.Positive.Pattern S N P polarity G) : SupportedBy M.parameters (a.meaning M) := by
    match a with
    | .recur i args =>
      exact SupportedBy.application.compose
        (((SupportedBy.project _ i).compose SupportedBy.second).pair ((SupportedBy.arguments M args).compose SupportedBy.first))
    | .fixed a => exact (formulaSupported M symbols a).compose SupportedBy.first
    | .tensor a b => exact (SupportedBy.tensor M.action).compose ((patternSupported M symbols a).pair (patternSupported M symbols b))
    | .lolli a b => exact (SupportedBy.lolli M.action).compose ((patternSupported M symbols a).pair (patternSupported M symbols b))
    | .conj a b => exact (SupportedBy.conj M.action).compose ((patternSupported M symbols a).pair (patternSupported M symbols b))
    | .plus a b => exact (SupportedBy.plus M.action).compose ((patternSupported M symbols a).pair (patternSupported M symbols b))
    | .bang a => exact (SupportedBy.bang M.action).compose (patternSupported M symbols a)
    | .all s a =>
      apply (SupportedBy.all M.action _).compose
      apply SupportedBy.curry
      apply (patternSupported M symbols a).compose
      exact (SupportedBy.second.pair (SupportedBy.first.compose SupportedBy.first)).pair (SupportedBy.second.compose SupportedBy.first)
    | .ex s a =>
      apply (SupportedBy.ex M.action _).compose
      apply SupportedBy.curry
      apply (patternSupported M symbols a).compose
      exact (SupportedBy.second.pair (SupportedBy.first.compose SupportedBy.first)).pair (SupportedBy.second.compose SupportedBy.first)
    | .nabla s allowed a =>
      apply (SupportedBy.nabla M.action).compose
      apply SupportedBy.curry
      apply (patternSupported M symbols a).compose
      exact (((SupportedBy.name _).compose SupportedBy.second).pair (SupportedBy.first.compose SupportedBy.first)).pair
        (SupportedBy.second.compose SupportedBy.first)
end

theorem formulaFresh (M : Scoped.SupportedModel S N) (symbols : PredicateParameters M) {G}
    (a : Inductive.Positive.Formula S N G) (env : Environment M.toModel G) (n : Lucifer.Nominal.Name)
    (outside : Lucifer.Nominal.Outside n M.parameters) (fresh : Fresh (M.toModel.envSpace G) n env) :
    Fresh M.action.assertions n ((a.meaning M).toFun env) :=
  supportedMapFresh _ (formulaSupported M symbols a) outside fresh

end Lucifer.HigherOrder.Nominal.PredicateWorld
