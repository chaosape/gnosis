import Lucifer.HigherOrder.Nominal.Quantified.Supported
import Lucifer.HigherOrder.Nominal.NameModel
import Lucifer.Nominal.Sets.BagModel

namespace Lucifer.HigherOrder.Nominal
open Lucifer.Nominal.Sets

/-- A nontrivial resource instance: an observed name owns exactly one token
    with that name. Permutations move ownership and resource identity together. -/
def bagInterpretation (S : Signature) (n : Lucifer.Nominal.Name) : SupportedInterpretation S (.base 0) where
  terms := nameTerms S n
  resources := Lucifer.Nominal.Bag.model.asResource
  action := BagModel.resources
  observe := BagModel.ownership

theorem bagAtom {S G} (n : Lucifer.Nominal.Name) (t : Term S G (.base 0))
    (env : Environment (nameTerms S n) G) (r : Lucifer.Nominal.Bag) :
    Quantified.interp (bagInterpretation S n).forget (Lucifer.HigherOrder.Quantified.atom t) env r <->
      r = Lucifer.Nominal.Bag.single (eval (nameTerms S n) t env) := Iff.rfl

end Lucifer.HigherOrder.Nominal
