import Logic.HigherOrder.Nominal.Quantified.Supported
import Logic.HigherOrder.Nominal.NameModel
import Logic.Nominal.Sets.BagModel

namespace Logic.HigherOrder.Nominal
open Logic.Nominal.Sets

/-- A nontrivial resource instance: an observed name owns exactly one token
    with that name. Permutations move ownership and resource identity together. -/
def bagInterpretation (S : Signature) (n : Logic.Nominal.Name) : SupportedInterpretation S (.base 0) where
  terms := nameTerms S n
  resources := Logic.Nominal.Bag.model.asResource
  action := BagModel.resources
  observe := BagModel.ownership

theorem bagAtom {S G} (n : Logic.Nominal.Name) (t : Term S G (.base 0))
    (env : Environment (nameTerms S n) G) (r : Logic.Nominal.Bag) :
    Quantified.interp (bagInterpretation S n).forget (Logic.HigherOrder.Quantified.atom t) env r <->
      r = Logic.Nominal.Bag.single (eval (nameTerms S n) t env) := Iff.rfl

end Logic.HigherOrder.Nominal
