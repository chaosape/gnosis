import Lucifer.HigherOrder.Nominal.Scoped.SupportedModel
import Lucifer.HigherOrder.Nominal.Scoped.NameModel
import Lucifer.Nominal.Sets.BagModel

namespace Lucifer.HigherOrder.Nominal
open Lucifer.Nominal.Sets

/-- Read a name from the concrete simple-type interpretation. Function
    values are applied to a fixed supported argument, so this observation
    has finite support and does not inspect their implementation. -/
def readName (S : Signature) : (A : Ty S.arity) -> Map ((nameTypes S).interp A) Space.names
  | .param i => nomatch i
  | .base _ | .con _ _ => Map.identity Space.names
  | .arrow A B => (readName S B).compose
      ((Map.application ((nameTypes S).interp A) ((nameTypes S).interp B)).compose
        ((Map.identity _).pair (Map.constant _ (nameValue 0 A))))

def observeSymbol (S : Signature) (p : Scoped.PredicateSymbol S) :
    Map (Space.finiteProduct p.arity (fun i => (nameTypes S).interp (p.domain i))) BagModel.resources.assertions := by
  cases p with
  | mk name arity domain =>
    cases arity with
    | zero => exact Map.constant _ (BagModel.owns 0)
    | succ n =>
      exact BagModel.ownership.compose
        ((readName S (domain 0)).compose (Map.project (fun i => (nameTypes S).interp (domain i)) 0))

/-- A supported model with nontrivial name-dependent ownership for the
    entire combined calculus, including lambda-valued arguments. -/
def scopedBagModel (S : Signature) (N : List (Ty S.arity)) : Scoped.SupportedModel S N where
  toScopedModel := allNameScoped S N
  resources := Lucifer.Nominal.Bag.model.asResource
  action := BagModel.resources
  predicate := observeSymbol S

end Lucifer.HigherOrder.Nominal
