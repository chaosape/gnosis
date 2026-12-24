import Lucifer.HigherOrder.Nominal.PredicateWorld.Signature
import Lucifer.HigherOrder.Nominal.PredicateWorld.Separation

namespace Lucifer.HigherOrder.Nominal.PredicateWorld
open Lucifer.Nominal (Name Outside)
open Lucifer.Nominal.Sets
variable {S : Signature} {N : List (Ty S.arity)}

theorem ownershipSupported {E : List Name} : SupportedBy E BagModel.ownership :=
  SupportedBy.ofEquiv (fun p _ a => ownershipEquivariant p a)

theorem ownsSupported (a : Name) : BagModel.resources.assertions.action.Supports [a] (BagModel.owns a) :=
  ownershipSupported.value (fun _ hp => hp a (.head []))

theorem readNameSupported (S : Signature) (A : Ty S.arity) : SupportedBy [0] (readName S A) := by
  induction A with
  | param i => nomatch i
  | base s | con s args ih => exact SupportedBy.identity
  | arrow A B ih jh =>
    exact jh.compose (SupportedBy.application.compose
      (SupportedBy.identity.pair (SupportedBy.constant _ (nameValueSupported 0 A))))

/-- The name-observing bag model satisfies the additional signature law for
    every arity, including predicates applied to supported function values. -/
theorem bagPredicateParameters (S : Signature) (N : List (Ty S.arity)) :
    PredicateParameters (scopedBagModel S N) := by
  intro p
  change SupportedBy [0] (observeSymbol S p)
  cases p with
  | mk name arity domain =>
    cases arity with
    | zero => exact SupportedBy.constant _ (ownsSupported 0)
    | succ n =>
      exact ownershipSupported.compose ((readNameSupported S (domain 0)).compose
        (SupportedBy.ofEquiv (fun _ _ _ => rfl)))

/-- This is a valid old supported model whose predicate symbols depend on
    an extra name not included among its term-signature parameters. -/
def hiddenNameModel (S : Signature) (N : List (Ty S.arity)) (a : Name) : Scoped.SupportedModel S N where
  toScopedModel := allNameScoped S N
  resources := Lucifer.Nominal.Bag.model.asResource
  action := BagModel.resources
  predicate := fun _ => Map.constant _ (BagModel.owns a)

def closedObservation (S : Signature) (N : List (Ty S.arity)) : Inductive.Positive.Formula S N [] :=
  .atom (.mk 0 0 (fun i => nomatch i)) (fun i => nomatch i)

theorem closedObservationMeaning (a : Name) :
    ((closedObservation S N).meaning (hiddenNameModel S N a)).toFun PUnit.unit = BagModel.owns a := rfl

theorem closedObservationNotFresh (a : Name) :
    Not (Fresh (hiddenNameModel S N a).action.assertions a
      (((closedObservation S N).meaning (hiddenNameModel S N a)).toFun PUnit.unit)) := ownershipNotFresh a

theorem hiddenSignatureFails (a : Name) (outside : Outside a [0]) :
    Not (PredicateParameters (hiddenNameModel S N a)) := by
  intro symbols
  exact closedObservationNotFresh a (formulaFresh _ symbols (closedObservation S N) PUnit.unit a outside
    (.intro [] (.intro (fun _ _ => rfl) (fun h => nomatch h))))

/-- Closed syntax does not imply freshness in the original model class.
    This counterexample uses an ordinary closed atomic formula, not a
    meta-level arbitrary replacement or an assumption of a desired theorem. -/
theorem closedSyntaxFreshnessFails (a : Name) (outside : Outside a [0]) :
    Outside a (hiddenNameModel S N a).parameters /\
    Fresh ((hiddenNameModel S N a).toModel.envSpace []) a PUnit.unit /\
    Not (Fresh (hiddenNameModel S N a).action.assertions a
      (((closedObservation S N).meaning (hiddenNameModel S N a)).toFun PUnit.unit)) :=
  .intro outside (.intro (.intro [] (.intro (fun _ _ => rfl) (fun h => nomatch h))) (closedObservationNotFresh a))

end Lucifer.HigherOrder.Nominal.PredicateWorld
