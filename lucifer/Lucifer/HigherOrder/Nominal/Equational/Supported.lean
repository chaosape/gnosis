import Lucifer.HigherOrder.Nominal.Equational.LinearSoundness
import Lucifer.HigherOrder.Nominal.Scoped.BagModel

namespace Lucifer.HigherOrder.Nominal.Equational
variable {S : Signature} {N : List (Ty S.arity)}

theorem supportedSoundness {G m} {w : World S N G} {Gamma : Scoped.Context S N G} {C : Scoped.Formula S N G}
    (proof : Derives m w Gamma C) (M : Scoped.SupportedModel S N) (env : Environment M.toModel G)
    (legal : World.Legal M.toScopedModel w env) (r : M.resources.pcm.Resource)
    (input : Scoped.interpContext M.forget Gamma env r) :
    ((M.formula C).toFun env).predicate.toFun r := by
  rw [M.agreement]
  exact soundness proof M.forget env legal r input

end Lucifer.HigherOrder.Nominal.Equational
