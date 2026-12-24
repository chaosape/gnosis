import Lucifer.HigherOrder.Conversion
import Lucifer.HigherOrder.Reduction
import Lucifer.HigherOrder.Nominal.Semantics

namespace Lucifer.HigherOrder.Nominal
open Lucifer.Nominal.Sets
universe u

theorem conversionSound {S G A} {t t' : Term S G A} (proof : Convert t t')
    (M : Model.{u} S) (env : Environment M G) : eval M t env = eval M t' env := by
  induction proof with
  | refl t => rfl
  | symm _ ih => exact (ih env).symm
  | trans _ _ ih jh => exact (ih env).trans (jh env)
  | @app G A B f g x y _ _ ih jh =>
    change (eval M f env).toFun (eval M x env) = (eval M g env).toFun (eval M y env)
    rw [ih, jh]
  | lam _ ih =>
    apply Map.ext
    funext x
    exact ih (x,env)
  | beta body x => exact betaSound M body x env
  | eta f => exact etaSound M f env

theorem normalizeFuelSound {S G A} (n : Nat) (t : Term S G A)
    (M : Model.{u} S) (env : Environment M G) :
    eval M (normalizeFuel n t).term env = eval M t env :=
  (conversionSound (normalizeFuelCorrect n t).1 M env).symm

end Lucifer.HigherOrder.Nominal
