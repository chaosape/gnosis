import Logic.HigherOrder.BetaEta.Confluence

namespace Logic.HigherOrder.BetaEta

/-- Prefer a head redex, otherwise traverse function, argument and binder
    bodies. Every selected step is a compatible beta/eta contraction. -/
def reduce {S G A} : Term S G A -> Option (Term S G A)
  | .var _ | .const _ _ => none
  | .lam b => match headEta b with
    | some f => some f
    | none => (reduce b).map Term.lam
  | .app f x => match headBeta f x with
    | some t => some t
    | none => match reduce f with
      | some g => some (.app g x)
      | none => (reduce x).map (Term.app f)

private theorem headBetaSound {S G A B} {f : Term S G (.arrow A B)} {x : Term S G A} {t}
    (h : headBeta f x = some t) : Step (.app f x) t := by
  unfold headBeta at h
  split at h
  . cases h; exact .beta _ _
  . cases h

theorem reduceSound {S G A} (t : Term S G A) {u} (h : reduce t = some u) : Step t u := by
  induction t with
  | var v => cases h
  | const c ts => cases h
  | lam b ih =>
    cases e : headEta b with
    | some f =>
      simp only [reduce, e, Option.some.injEq] at h
      cases h
      rw [headEtaSound e]
      exact .eta _
    | none =>
      cases eb : reduce b with
      | none => simp only [reduce, e, eb, Option.map_none] at h; cases h
      | some c =>
        simp only [reduce, e, eb, Option.map_some, Option.some.injEq] at h
        cases h
        exact .lam (ih eb)
  | app f x ih jh =>
    cases e : headBeta f x with
    | some b =>
      simp only [reduce, e, Option.some.injEq] at h
      cases h
      exact headBetaSound e
    | none =>
      cases ef : reduce f with
      | some g =>
        simp only [reduce, e, ef, Option.some.injEq] at h
        cases h
        exact .appLeft x (ih ef)
      | none =>
        cases ex : reduce x with
        | none => simp only [reduce, e, ef, ex, Option.map_none] at h; cases h
        | some y =>
          simp only [reduce, e, ef, ex, Option.map_some, Option.some.injEq] at h
          cases h
          exact .appRight f (jh ex)

theorem Step.reducible {S G A} {t u : Term S G A} (p : Step t u) :
    Exists fun v => reduce t = some v := by
  induction p with
  | beta b x => exact .intro _ rfl
  | eta f => exact .intro f (by simp only [reduce, headEtaComplete])
  | @appLeft G A B f g x p ih =>
    let .intro next enext := ih
    cases e : headBeta f x with
    | some b => exact .intro b (by simp only [reduce, e])
    | none => exact .intro (.app next x) (by simp only [reduce, e, enext])
  | @appRight G A B f x z p ih =>
    let .intro y ey := ih
    cases e : headBeta f x with
    | some b => exact .intro b (by simp only [reduce, e])
    | none =>
      cases ef : reduce f with
      | some g => exact .intro (.app g x) (by simp only [reduce, e, ef])
      | none => exact .intro (.app f y) (by simp only [reduce, e, ef, ey, Option.map_some])
  | @lam G A B b c p ih =>
    cases e : headEta b with
    | some f => exact .intro f (by simp only [reduce, e])
    | none =>
      let .intro d ed := ih
      exact .intro (.lam d) (by simp only [reduce, e, ed, Option.map_some])

def Normal {S G A} (t : Term S G A) : Prop := forall u, Not (Step t u)

theorem reduceNone_iff {S G A} (t : Term S G A) : reduce t = none <-> Normal t := by
  constructor
  . intro h u step
    let .intro v hv := step.reducible
    rw [h] at hv
    cases hv
  . intro normal
    cases e : reduce t with
    | none => rfl
    | some u => exact False.elim (normal u (reduceSound t e))

local instance {S G A} : WellFoundedRelation (Term S G A) where
  rel := fun u t => Step t u
  wf := wellFounded

/-- Total executable beta/eta normalization. Termination follows from
    reducibility, independently of confluence, conversion and model validity. -/
def normalize {S G A} (t : Term S G A) : Term S G A :=
  match _e : reduce t with
  | none => t
  | some u => normalize u
termination_by t
decreasing_by exact reduceSound t _e

theorem normalizeCorrect {S G A} (t : Term S G A) :
    Steps t (normalize t) /\ Normal (normalize t) := by
  induction strongNormalization t with
  | intro t next ih =>
    rw [normalize.eq_def]
    cases e : reduce t with
    | none => exact .intro (.refl t) ((reduceNone_iff t).mp e)
    | some u =>
      have h := ih u (reduceSound t e)
      exact .intro (.cons (reduceSound t e) h.1) h.2

theorem Normal.noFurtherSteps {S G A} {t u : Term S G A} (normal : Normal t)
    (steps : Steps t u) : t = u := by
  cases steps with
  | refl _ => rfl
  | cons step rest => exact False.elim (normal _ step)

theorem normalUnique {S G A} {t u v : Term S G A} (p : Steps t u) (q : Steps t v)
    (hu : Normal u) (hv : Normal v) : u = v := by
  let .intro w hw := confluence p q
  exact (hu.noFurtherSteps hw.1).trans (hv.noFurtherSteps hw.2).symm

theorem normalizeConvert {S G A} (t : Term S G A) : Convert t (normalize t) :=
  (normalizeCorrect t).1.convert

theorem normalizeOfNormal {S G A} {t : Term S G A} (h : Normal t) : normalize t = t :=
  (h.noFurtherSteps (normalizeCorrect t).1).symm

theorem normalizeIdempotent {S G A} (t : Term S G A) : normalize (normalize t) = normalize t :=
  normalizeOfNormal (normalizeCorrect t).2

theorem normalizeEqOfSteps {S G A} {t u : Term S G A} (p : Steps t u) :
    normalize t = normalize u :=
  normalUnique (normalizeCorrect t).1 (p.trans (normalizeCorrect u).1)
    (normalizeCorrect t).2 (normalizeCorrect u).2

theorem Join.trans {S G A} {t u v : Term S G A} (p : Join t u) (q : Join u v) : Join t v := by
  let .intro a ha := p
  let .intro b hb := q
  let .intro c hc := confluence ha.2 hb.1
  exact .intro c (.intro (ha.1.trans hc.1) (hb.2.trans hc.2))

theorem convertJoin {S G A} {t u : Term S G A} (p : Convert t u) : Join t u := by
  induction p with
  | refl t => exact joinRefl t
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | app _ _ ih jh => exact ih.app jh
  | lam _ ih => exact ih.lam
  | beta b x => exact .intro _ (.intro (.single (.beta b x)) (.refl _))
  | eta f => exact .intro _ (.intro (.single (.eta f)) (.refl _))

/-- Normal forms characterize the entire existing conversion judgment,
    including conversion within arguments and beneath arbitrary binders. -/
theorem convert_iff_normalize_eq {S G A} (t u : Term S G A) :
    Convert t u <-> normalize t = normalize u := by
  constructor
  . intro p
    let .intro v hv := convertJoin p
    exact (normalizeEqOfSteps hv.1).trans (normalizeEqOfSteps hv.2).symm
  . intro h
    have p := normalizeConvert t
    rw [h] at p
    exact p.trans (normalizeConvert u).symm

end Logic.HigherOrder.BetaEta
