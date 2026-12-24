import Lucifer.HigherOrder.Conversion

namespace Lucifer.HigherOrder

/-- Compatible beta reduction. Eta belongs to conversion, not this strategy. -/
inductive Step {S : Signature} : {G : List (Ty S.arity)} -> {A : Ty S.arity} ->
    Term S G A -> Term S G A -> Prop where
  | beta {G A B} (body : Term S (A :: G) B) (x : Term S G A) :
      Step (.app (.lam body) x) (instantiate body x)
  | appLeft {G A B} {f g : Term S G (.arrow A B)} (x : Term S G A) :
      Step f g -> Step (.app f x) (.app g x)
  | appRight {G A B} (f : Term S G (.arrow A B)) {x y : Term S G A} :
      Step x y -> Step (.app f x) (.app f y)
  | lam {G A B} {t u : Term S (A :: G) B} : Step t u -> Step (.lam t) (.lam u)

theorem Step.convert {S G A} {t u : Term S G A} (p : Step t u) : Convert t u := by
  induction p with
  | beta body x => exact .beta body x
  | appLeft x _ ih => exact .app ih (.refl x)
  | appRight f _ ih => exact .app (.refl f) ih
  | lam _ ih => exact .lam ih

def headBeta {S G A B} (f : Term S G (.arrow A B)) (x : Term S G A) : Option (Term S G B) :=
  match f with
  | .lam body => some (instantiate body x)
  | _ => none

/-- Deterministic leftmost beta reduction, including reduction under lambdas.
    This is a terminating single-step traversal, not an unbounded evaluator. -/
def reduce {S G A} : Term S G A -> Option (Term S G A)
  | .var _ | .const _ _ => none
  | .lam body => (reduce body).map Term.lam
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
  | const c inst => cases h
  | lam body ih =>
    cases e : reduce body with
    | none => simp only [reduce, e, Option.map_none] at h; cases h
    | some b =>
      simp only [reduce, e, Option.map_some, Option.some.injEq] at h
      cases h
      exact .lam (ih e)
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

/-- If any compatible beta step exists, the strategy finds a step.
    It need not select the same redex as the supplied derivation. -/
theorem Step.reducible {S G A} {t u : Term S G A} (p : Step t u) :
    Exists fun v => reduce t = some v := by
  induction p with
  | beta body x => exact .intro _ rfl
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
  | lam p ih =>
    let .intro b eb := ih
    exact .intro (.lam b) (by simp only [reduce, eb, Option.map_some])

def BetaNormal {S G A} (t : Term S G A) : Prop := forall u, Not (Step t u)

theorem reduceNone_iff {S G A} (t : Term S G A) : reduce t = none <-> BetaNormal t := by
  constructor
  . intro h u step
    let .intro v hv := step.reducible
    rw [h] at hv
    cases hv
  . intro normal
    cases e : reduce t with
    | none => rfl
    | some u => exact False.elim (normal u (reduceSound t e))

/-- Exhaustion never claims normality. Both outcomes retain a typed term. -/
structure ReductionResult (S : Signature) (G : List (Ty S.arity)) (A : Ty S.arity) where
  term : Term S G A
  finished : Bool

def normalizeFuel {S G A} : Nat -> Term S G A -> ReductionResult S G A
  | 0, t => {term := t, finished := (reduce t).isNone}
  | n + 1, t => match reduce t with
    | none => {term := t, finished := true}
    | some u => normalizeFuel n u

theorem normalizeFuelCorrect {S G A} (n : Nat) (t : Term S G A) :
    Convert t (normalizeFuel n t).term /\
      ((normalizeFuel n t).finished = true -> BetaNormal (normalizeFuel n t).term) := by
  induction n generalizing t with
  | zero =>
    constructor
    . exact .refl _
    . intro h
      apply (reduceNone_iff t).mp
      simpa only [normalizeFuel, Option.isNone_iff_eq_none] using h
  | succ n ih =>
    cases e : reduce t with
    | none =>
      simpa only [normalizeFuel, e] using
        And.intro (Convert.refl t) (fun (_ : true = true) => (reduceNone_iff t).mp e)
    | some u =>
      have h := ih u
      simpa only [normalizeFuel, e] using
        And.intro ((reduceSound t e).convert.trans h.1) h.2

/-- Equal reduction results justify conversion even if fuel was exhausted.
    Normal-form comparison is sufficient, not claimed complete for beta/eta. -/
theorem convertOfReductionEq {S G A} (t v : Term S G A) (n m : Nat)
    (h : (normalizeFuel n t).term = (normalizeFuel m v).term) : Convert t v := by
  have left := (normalizeFuelCorrect n t).1
  have right := (normalizeFuelCorrect m v).1
  rw [h] at left
  exact left.trans right.symm


end Lucifer.HigherOrder
