import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Judgment

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution liftSubstitution instantiateSubstitution)
variable {S : Signature} {N G : List (Ty S.arity)} {s : Ty S.arity}

theorem extendAdmissible {H} {w : World S N G} {v : World S N H} {sigma : Substitution S G H}
    (legal : Admissible w v sigma) (t : Term S H s) : Admissible (w.ordinary s) v (extend sigma t) := by
  have eq : @Eq (Substitution S (s :: G) H)
      (composeSubstitution (liftSubstitution s sigma) (instantiateSubstitution s t)) (extend sigma t) := by
    funext r z
    cases z with
    | here => rfl
    | there i => exact instantiateWeaken (sigma i) t
  rw [<- eq]
  exact (legal.liftOrdinary s).compose (Admissible.instantiate v t)

theorem weakenExtend {H} (sigma : Substitution S G H) (t : Term S H s) :
    @Eq (Substitution S G H) (composeSubstitution (weakeningSubstitution s) (extend sigma t)) sigma := rfl

theorem instantiateExtend {H} (sigma : Substitution S G H) (t : Term S G s) :
    @Eq (Substitution S (s :: G) H) (composeSubstitution (instantiateSubstitution s t) sigma)
      (extend sigma (subst sigma t)) := by
  funext r z
  cases z <;> rfl

theorem weakenContextValue {H} (g : Context S N G) (v : World S N H)
    (sigma : Substitution S G H) (t : Term S H s) (r) :
    context (weakenContext s g) v (extend sigma t) r = context g v sigma r := by
  change context (substituteContext (weakeningSubstitution s) g) v (extend sigma t) r = _
  rw [predicateEq (contextSubstitution g (weakeningSubstitution s))]
  rfl

theorem weakenFormulaValue {H} (c : Formula S N G) (v : World S N H)
    (sigma : Substitution S G H) (t : Term S H s) (r) :
    interpretFormula (weakenFormula s c) v (extend sigma t) r = interpretFormula c v sigma r := by
  unfold weakenFormula
  rw [predicateEq (interpretFormulaSubstitution c (weakeningSubstitution s))]
  rfl

theorem instantiateValue {H} (a : Formula S N (s :: G)) (v : World S N H)
    (sigma : Substitution S G H) (t : Term S G s) (r) :
    interpretFormula (instantiate s t a) v sigma r = interpretFormula a v (extend sigma (subst sigma t)) r := by
  unfold instantiate
  rw [predicateEq (interpretFormulaSubstitution a (instantiateSubstitution s t))]
  simp only [reindex, instantiateExtend]

theorem Realizes.allRight {w : World S N G} {g a}
    (h : Realizes (w.ordinary s) (weakenContext s g) a) : Realizes w g (.all s a) := by
  intro H v sigma legal r hr
  refine @enter S N G (every (interpretFormula a)) (everyNatural _) H v sigma r ?_
  intro J u tau permitted t
  apply h u _ (extendAdmissible (legal.compose permitted) t)
  rw [weakenContextValue]
  exact contextNatural g sigma tau permitted r hr

theorem Realizes.allLeft {w : World S N G} {g a c} (t : Term S G s)
    (h : Realizes w (instantiate s t a :: g) c) : Realizes w (.all s a :: g) c := by
  intro H v sigma legal r hr
  refine localTensor (formulaCandidate c).closed ?_ hr
  intro J u tau permitted d e hd he
  have universal : every (interpretFormula a) u (composeSubstitution sigma tau) d :=
    everyClosed (formulaCandidate a).closed u _ d hd
  apply h u _ (legal.compose permitted)
  refine tensorIntro (formulaCandidate _).natural (contextNatural g) ?_ he
  rw [instantiateValue]
  exact everyHere universal _

theorem Realizes.exRight {w : World S N G} {g a} (t : Term S G s)
    (h : Realizes w g (instantiate s t a)) : Realizes w g (.ex s a) := by
  intro H v sigma legal r hr
  refine @enter S N G (some (interpretFormula a)) (someNatural (formulaCandidate a).natural) H v sigma r ?_
  refine .intro (subst sigma t) ?_
  have result := h v sigma legal r hr
  rwa [instantiateValue] at result

theorem Realizes.exLeft {w : World S N G} {g a c}
    (h : Realizes (w.ordinary s)
      (instantiate s (Scoped.freshTerm s) (weakenFormula s a) :: weakenContext s g) (weakenFormula s c)) :
    Realizes w (.ex s a :: g) c := by
  simp only [instantiate, instantiateWeakenFormula] at h
  intro H v sigma legal r hr
  refine localTensor (formulaCandidate c).closed ?_ hr
  intro J u tau permitted d e hd he
  refine appendLeft (formulaCandidate c).closed ?_ hd
  intro L z rho admitted f hf
  let .intro t ht := hf
  have result := h z (extend (composeSubstitution (composeSubstitution sigma tau) rho) t)
    (extendAdmissible ((legal.compose permitted).compose admitted) t) (f ++ substituteContext rho e) (by
      refine tensorIntro (formulaCandidate a).natural (contextNatural _) ht ?_
      rw [weakenContextValue]
      exact contextNatural g _ rho admitted e he)
  rwa [weakenFormulaValue] at result

theorem Realizes.blockRight {w : World S N G} {g b} (bodies : Context S N (s :: G)) (allowed : List.Mem s N)
    (h : Realizes (w.fresh s allowed) (bodies ++ weakenContext s g) b) :
    Realizes w (bodies.map (.nabla s allowed) ++ g) (.nabla s allowed b) := by
  intro H v sigma legal r hr
  have value : nabla allowed (context (bodies ++ weakenContext s g)) v sigma r := contextBlock bodies g allowed v sigma r hr
  refine @localClose S N G H v sigma (block allowed (context (bodies ++ weakenContext s g)))
    (nabla allowed (interpretFormula b)) (closeClosed _) ?_ r value
  intro J u tau permitted f hf
  let .intro bs (.intro d (.intro eq opened)) := hf
  subst f
  exact @enter S N G (block allowed (interpretFormula b)) (blockNatural allowed (formulaCandidate b).natural)
    J u _ _ (.intro bs (.intro d (.intro rfl (h (u.fresh s allowed) _
      ((legal.compose permitted).liftFresh s allowed) _ opened))))

theorem Realizes.blockLeft {w : World S N G} {g c} (bodies : Context S N (s :: G)) (allowed : List.Mem s N)
    (h : Realizes (w.fresh s allowed) (bodies ++ weakenContext s g) (weakenFormula s c)) :
    Realizes w (bodies.map (.nabla s allowed) ++ g) c := by
  intro H v sigma legal r hr
  have value : nabla allowed (context (bodies ++ weakenContext s g)) v sigma r := contextBlock bodies g allowed v sigma r hr
  refine localClose (formulaCandidate c).closed ?_ value
  intro J u tau permitted f hf
  let .intro bs (.intro d (.intro eq opened)) := hf
  subst f
  have result := h (u.fresh s allowed) _ ((legal.compose permitted).liftFresh s allowed) _ opened
  unfold weakenFormula at result
  rw [predicateEq (interpretFormulaSubstitution c (weakeningSubstitution s))] at result
  simp only [reindex, weakenLift] at result
  exact dischargeFresh allowed (formulaCandidate c).closed (formulaCandidate c).natural result

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
