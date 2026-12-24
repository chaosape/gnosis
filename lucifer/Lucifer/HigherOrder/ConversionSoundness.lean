import Lucifer.HigherOrder.Conversion
import Lucifer.HigherOrder.Semantics
import Lucifer.HigherOrder.Reduction

namespace Lucifer.HigherOrder

universe u

theorem Convert.sound {S G A} {t u : Term S G A} (p : Convert t u)
    (M : Model.{u} S) (env : Environment M G) : eval M t env = eval M u env := by
  induction p with
  | refl t => rfl
  | symm _ ih => exact (ih env).symm
  | trans _ _ ih jh => exact (ih env).trans (jh env)
  | app _ _ ih jh => simp only [eval, ih, jh]; rfl
  | lam _ ih => funext x; exact ih (env.extend x)
  | beta body x => exact betaSound M body x env
  | eta f => exact etaSound M f env

theorem normalizeFuelSound {S G A} (n : Nat) (t : Term S G A)
    (M : Model.{u} S) (env : Environment M G) :
    eval M (normalizeFuel n t).term env = eval M t env :=
  ((normalizeFuelCorrect n t).1.sound M env).symm


end Lucifer.HigherOrder
