import Logic.HigherOrder.BetaEta.Reduction

namespace Logic.HigherOrder.BetaEta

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

theorem StronglyNormalizing.unrename {S G D A} (t : Term S G A) (rho : Renaming G D)
    (h : StronglyNormalizing (HigherOrder.rename rho t)) : StronglyNormalizing t := by
  generalize eq : HigherOrder.rename rho t = u at h
  induction h generalizing t with
  | intro u next ih =>
    cases eq
    exact Acc.intro t (fun v p => ih (HigherOrder.rename rho v) (p.renaming rho) v rfl)

theorem StronglyNormalizing.function {S G A B} {f : Term S G (.arrow A B)} {x : Term S G A}
    (h : StronglyNormalizing (.app f x)) : StronglyNormalizing f := by
  generalize eq : Term.app f x = t at h
  induction h generalizing f with
  | intro t next ih =>
    cases eq
    exact Acc.intro f (fun g p => ih (.app g x) (.appLeft x p) rfl)

theorem StronglyNormalizing.lam {S G A B} {b : Term S (A :: G) B}
    (h : StronglyNormalizing b) : StronglyNormalizing (.lam b) := by
  induction h with
  | intro b next ih =>
    apply Acc.intro
    intro u step
    rcases step.view with inner | root
    . let .intro c hc := inner
      rw [hc.2]
      exact ih c hc.1
    . have hb : StronglyNormalizing b := Acc.intro b next
      rw [headEtaSound root] at hb
      exact StronglyNormalizing.unrename u Var.there hb.function

end Logic.HigherOrder.BetaEta
