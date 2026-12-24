import Lucifer.HigherOrder.Confluence

namespace Lucifer.HigherOrder

/-- A reduction can only contract an application or descend into a subterm.
    Stating the view at an arbitrary result type avoids assuming injectivity
    of an instantiated constant's type scheme. -/
def StepCases {S G A} (t u : Term S G A) : Prop :=
  match t with
  | .var _ | .const _ _ => False
  | .lam body => Exists fun b => Step body b /\ u = .lam b
  | .app f x =>
      (Exists fun g => Step f g /\ u = .app g x) \/
      (Exists fun y => Step x y /\ u = .app f y) \/ headBeta f x = some u

theorem Step.view {S G A} {t u : Term S G A} (p : Step t u) : StepCases t u := by
  cases p with
  | beta body x => exact .inr (.inr rfl)
  | appLeft x h => exact .inl (.intro _ (.intro h rfl))
  | appRight f h => exact .inr (.inl (.intro _ (.intro h rfl)))
  | lam h => exact .intro _ (.intro h rfl)

private theorem renameLambda {S G D A} (t : Term S G A) (rho : Renaming G D) :
    match rename rho t with
    | .lam body => Exists fun b => t = .lam b /\ body = rename (rho.lift _) b
    | _ => True := by
  cases t with
  | var _ => trivial
  | const _ _ => trivial
  | app _ _ => trivial
  | lam body => exact .intro body (.intro rfl rfl)

theorem Step.renaming {S G D A} {t u : Term S G A} (p : Step t u)
    (rho : Renaming G D) : Step (rename rho t) (rename rho u) := by
  induction p generalizing D with
  | beta body x =>
    simp only [rename, renameInstantiate]
    exact .beta _ _
  | appLeft x _ ih => exact .appLeft _ (ih rho)
  | appRight f _ ih => exact .appRight _ (ih rho)
  | lam _ ih => exact .lam (ih (rho.lift _))

/-- Renaming does not introduce a beta redex, even when variables are merged. -/
theorem reflectRenamedStep {S G D A} (t : Term S G A) (rho : Renaming G D)
    {u : Term S D A} (p : Step (rename rho t) u) :
    Exists fun v => Step t v /\ u = rename rho v := by
  induction t generalizing D with
  | var v => exact False.elim p.view
  | const c types => exact False.elim p.view
  | lam body ih =>
    let .intro b hb := p.view
    let .intro v hv := ih (rho.lift _) hb.1
    exact .intro (.lam v) (.intro (.lam hv.1) (by rw [hb.2, hv.2]; rfl))
  | app f x ih jh =>
    rcases p.view with hf | hx | root
    . let .intro g hg := hf
      let .intro v hv := ih rho hg.1
      exact .intro (.app v x) (.intro (.appLeft x hv.1) (by rw [hg.2, hv.2]; rfl))
    . let .intro y hy := hx
      let .intro v hv := jh rho hy.1
      exact .intro (.app f v) (.intro (.appRight f hv.1) (by rw [hy.2, hv.2]; rfl))
    . have shape := renameLambda f rho
      unfold headBeta at root
      split at root
      . rename_i other body eq
        rw [eq] at shape
        let .intro b hb := shape
        cases hb.1
        cases root
        refine .intro (instantiate b x) (.intro (.beta b x) ?_)
        rw [renameInstantiate]
        rw [hb.2]
      . cases root

def StronglyNormalizing {S G A} (t : Term S G A) : Prop :=
  Acc (fun u t => Step t u) t

theorem StronglyNormalizing.next {S G A} {t u : Term S G A}
    (h : StronglyNormalizing t) (p : Step t u) : StronglyNormalizing u := h.inv p

theorem StronglyNormalizing.rename {S G D A} {t : Term S G A}
    (h : StronglyNormalizing t) (rho : Renaming G D) : StronglyNormalizing (rename rho t) := by
  induction h generalizing D with
  | intro t next ih =>
    apply Acc.intro
    intro u step
    let .intro v hv := reflectRenamedStep t rho step
    rw [hv.2]
    exact ih v hv.1 rho

theorem StronglyNormalizing.lam {S G A B} {body : Term S (A :: G) B}
    (h : StronglyNormalizing body) : StronglyNormalizing (.lam body) := by
  induction h with
  | intro body next ih =>
    apply Acc.intro
    intro u step
    let .intro b hb := step.view
    rw [hb.2]
    exact ih b hb.1

end Lucifer.HigherOrder
