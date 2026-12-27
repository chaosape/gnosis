import Logic.HigherOrder.BetaEtaCheck
import Logic.HigherOrder.ConversionSoundness

namespace Logic.HigherOrder

universe u

/-- A separate semantic bridge; normalization and completeness do not depend
    on a model interpretation. -/
theorem normalizeBetaEtaSound {S G A} (t : Term S G A) (M : Model.{u} S)
    (env : Environment M G) : eval M (BetaEta.normalize t) env = eval M t env :=
  ((BetaEta.normalizeConvert t).sound M env).symm

theorem checkBetaEtaValid {S G A} {t v : Term S G A} (h : checkBetaEta t v = true)
    (M : Model.{u} S) (env : Environment M G) : eval M t env = eval M v env :=
  (checkBetaEtaSound h).sound M env

end Logic.HigherOrder
