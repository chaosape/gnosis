import Lucifer.HigherOrder.BetaCheck
import Lucifer.HigherOrder.ConversionSoundness

namespace Lucifer.HigherOrder

universe u

theorem normalizeSound {S G A} (t : Term S G A) (M : Model.{u} S) (env : Environment M G) :
    eval M (normalize t) env = eval M t env := ((normalizeConvert t).sound M env).symm

theorem checkBetaValid {S G A} {t v : Term S G A} (h : checkBeta t v = true)
    (M : Model.{u} S) (env : Environment M G) : eval M t env = eval M v env :=
  (checkBetaSound h).sound M env

end Lucifer.HigherOrder
