import Lucifer.HigherOrder.StrongNormalization

namespace Lucifer.HigherOrder

local instance {S G A} : WellFoundedRelation (Term S G A) where
  rel := fun u t => Step t u
  wf := betaWellFounded

/-- A total executable beta normalizer. Its recursion follows the checked
    reduction relation, whose well-foundedness was proved independently. -/
def normalize {S G A} (t : Term S G A) : Term S G A :=
  match _e : reduce t with
  | none => t
  | some u => normalize u
termination_by t
decreasing_by exact reduceSound t _e

theorem normalizeCorrect {S G A} (t : Term S G A) :
    BetaSteps t (normalize t) /\ BetaNormal (normalize t) := by
  induction strongNormalization t with
  | intro t next ih =>
    rw [normalize.eq_def]
    cases e : reduce t with
    | none => exact .intro (.refl t) ((reduceNone_iff t).mp e)
    | some u =>
      have h := ih u (reduceSound t e)
      exact .intro (.cons (reduceSound t e) h.1) h.2

theorem BetaSteps.convert {S G A} {t u : Term S G A} (p : BetaSteps t u) : Convert t u := by
  induction p with
  | refl t => exact .refl t
  | cons step rest ih => exact step.convert.trans ih

theorem normalizeConvert {S G A} (t : Term S G A) : Convert t (normalize t) :=
  (normalizeCorrect t).1.convert

theorem normalizeOfNormal {S G A} {t : Term S G A} (h : BetaNormal t) : normalize t = t :=
  (h.noFurtherSteps (normalizeCorrect t).1).symm

theorem normalizeIdempotent {S G A} (t : Term S G A) : normalize (normalize t) = normalize t :=
  normalizeOfNormal (normalizeCorrect t).2

theorem normalizeEqOfSteps {S G A} {t u : Term S G A} (p : BetaSteps t u) :
    normalize t = normalize u :=
  betaNormalUnique (normalizeCorrect t).1 (p.trans (normalizeCorrect u).1)
    (normalizeCorrect t).2 (normalizeCorrect u).2

theorem normalizeFuelAgrees {S G A} (t : Term S G A) (n : Nat)
    (h : (normalizeFuel n t).finished = true) : (normalizeFuel n t).term = normalize t :=
  betaNormalUnique (normalizeFuelSteps n t) (normalizeCorrect t).1
    ((normalizeFuelCorrect n t).2 h) (normalizeCorrect t).2

/-- Beta equivalence contains forward and backward compatible beta steps.
    It deliberately does not include the eta rule of Convert. -/
abbrev BetaEquivalent {S G A} := Closure (fun t u : Term S G A => Step t u \/ Step u t)

theorem BetaSteps.equivalent {S G A} {t u : Term S G A} (p : BetaSteps t u) : BetaEquivalent t u :=
  p.map (T := fun t u => Step t u \/ Step u t) id (fun h => Or.inl h)

theorem BetaEquivalent.symm {S G A} {t u : Term S G A} (p : BetaEquivalent t u) :
    BetaEquivalent u t := by
  induction p with
  | refl t => exact .refl t
  | cons step rest ih => exact ih.trans (.single step.symm)

theorem betaEquivalent_iff_normalize_eq {S G A} (t u : Term S G A) :
    BetaEquivalent t u <-> normalize t = normalize u := by
  constructor
  . intro p
    induction p with
    | refl t => rfl
    | cons step rest ih =>
      cases step with
      | inl h => exact (normalizeEqOfSteps (.single h)).trans ih
      | inr h => exact (normalizeEqOfSteps (.single h)).symm.trans ih
  . intro h
    have left := (normalizeCorrect t).1.equivalent
    have right := (normalizeCorrect u).1.equivalent
    rw [h] at left
    exact left.trans right.symm

theorem BetaEquivalent.convert {S G A} {t u : Term S G A} (p : BetaEquivalent t u) : Convert t u := by
  have eq := (betaEquivalent_iff_normalize_eq t u).mp p
  have left := normalizeConvert t
  rw [eq] at left
  exact left.trans (normalizeConvert u).symm

theorem BetaEquivalent.app {S G A B} {f g : Term S G (.arrow A B)} {x y : Term S G A}
    (p : BetaEquivalent f g) (q : BetaEquivalent x y) : BetaEquivalent (.app f x) (.app g y) := by
  have left := p.map (T := fun t u => Step t u \/ Step u t) (fun f => Term.app f x)
    (fun h => h.elim (fun h => .inl (.appLeft x h)) (fun h => .inr (.appLeft x h)))
  have right := q.map (T := fun t u => Step t u \/ Step u t) (Term.app g)
    (fun h => h.elim (fun h => .inl (.appRight g h)) (fun h => .inr (.appRight g h)))
  exact left.trans right

theorem BetaEquivalent.lam {S G A B} {t u : Term S (A :: G) B} (p : BetaEquivalent t u) :
    BetaEquivalent (.lam t) (.lam u) :=
  p.map (T := fun t u => Step t u \/ Step u t) Term.lam
    (fun h => h.elim (fun h => .inl (.lam h)) (fun h => .inr (.lam h)))

theorem BetaEquivalent.substitution {S G D A} {t u : Term S G A} (p : BetaEquivalent t u)
    (sigma : Substitution S G D) : BetaEquivalent (subst sigma t) (subst sigma u) := by
  induction p with
  | refl t => exact .refl _
  | cons step rest ih =>
    have lifted : BetaEquivalent (subst sigma _) (subst sigma _) :=
      step.elim
        (fun h => (h.parallel.substitution sigma sigma (fun v => .refl (sigma v))).betaSteps.equivalent)
        (fun h => (h.parallel.substitution sigma sigma (fun v => .refl (sigma v))).betaSteps.equivalent.symm)
    exact lifted.trans ih

end Lucifer.HigherOrder
