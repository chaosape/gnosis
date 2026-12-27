import Logic.HigherOrder.BetaEta.Pruning
import Logic.HigherOrder.ReductionStructure

namespace Logic.HigherOrder.BetaEta

/-- Contract a head eta redex only when its last argument is the bound
    variable and the function can be moved out of the binder. -/
def headEta {S G A B} : Term S (A :: G) B -> Option (Term S G (.arrow A B))
  | .app f (.var .here) => prune PartialRenaming.drop f
  | _ => none

theorem headEtaSound {S G A B} {b : Term S (A :: G) B} {f : Term S G (.arrow A B)}
    (h : headEta b = some f) : b = .app (weaken A f) (.var .here) := by
  unfold headEta at h
  split at h
  . rw [weakenDrop h]
  . cases h

theorem headEtaComplete {S G A B} (f : Term S G (.arrow A B)) :
    headEta (.app (weaken A f) (.var .here)) = some f := dropWeaken f

theorem headEtaRename {S G D A B} (b : Term S (A :: G) B) (rho : Renaming G D) :
    headEta (rename (rho.lift A) b) = (headEta b).map (rename rho) := by
  cases b with
  | var v => rfl
  | const c ts => rfl
  | lam b => rfl
  | app f x =>
    cases x with
    | const c ts => rfl
    | app g y => rfl
    | lam b => rfl
    | var v =>
      cases v with
      | here => exact dropRenameLift f rho
      | there v => rfl

/-- Compatible beta and eta contraction. This relation is separate from the
    existing beta-only strategy and from the symmetric Convert judgment. -/
inductive Step {S : Signature} : {G : List (Ty S.arity)} -> {A : Ty S.arity} ->
    Term S G A -> Term S G A -> Prop where
  | beta {G A B} (b : Term S (A :: G) B) (x : Term S G A) :
      Step (.app (.lam b) x) (instantiate b x)
  | eta {G A B} (f : Term S G (.arrow A B)) :
      Step (.lam (.app (weaken A f) (.var .here))) f
  | appLeft {G A B} {f g : Term S G (.arrow A B)} (x : Term S G A) :
      Step f g -> Step (.app f x) (.app g x)
  | appRight {G A B} (f : Term S G (.arrow A B)) {x y : Term S G A} :
      Step x y -> Step (.app f x) (.app f y)
  | lam {G A B} {t u : Term S (A :: G) B} : Step t u -> Step (.lam t) (.lam u)

abbrev Steps {S G A} := Closure (@Step S G A)

theorem Step.convert {S G A} {t u : Term S G A} (p : Step t u) : Convert t u := by
  induction p with
  | beta b x => exact .beta b x
  | eta f => exact .eta f
  | appLeft x _ ih => exact .app ih (.refl x)
  | appRight f _ ih => exact .app (.refl f) ih
  | lam _ ih => exact .lam ih

theorem Steps.convert {S G A} {t u : Term S G A} (p : Steps t u) : Convert t u := by
  induction p with
  | refl t => exact .refl t
  | cons h _ ih => exact h.convert.trans ih

theorem Step.renaming {S G D A} {t u : Term S G A} (p : Step t u)
    (rho : Renaming G D) : Step (rename rho t) (rename rho u) := by
  induction p generalizing D with
  | beta b x =>
    simpa only [rename, renameInstantiate] using Step.beta
      (rename (rho.lift _) b) (rename rho x)
  | eta f => simpa only [rename, renameWeaken, Renaming.lift] using Step.eta (rename rho f)
  | appLeft x _ ih => exact .appLeft _ (ih rho)
  | appRight f _ ih => exact .appRight _ (ih rho)
  | lam _ ih => exact .lam (ih (rho.lift _))

theorem Step.substitution {S G D A} {t u : Term S G A} (p : Step t u)
    (sigma : Substitution S G D) : Step (subst sigma t) (subst sigma u) := by
  induction p generalizing D with
  | beta b x =>
    simpa only [subst, substInstantiate] using Step.beta
      (subst (sigma.lift _) b) (subst sigma x)
  | eta f => simpa only [subst, substWeaken, Substitution.lift] using Step.eta (subst sigma f)
  | appLeft x _ ih => exact .appLeft _ (ih sigma)
  | appRight f _ ih => exact .appRight _ (ih sigma)
  | lam _ ih => exact .lam (ih (sigma.lift _))

theorem Steps.app {S G A B} {f g : Term S G (.arrow A B)} {x y : Term S G A}
    (p : Steps f g) (q : Steps x y) : Steps (.app f x) (.app g y) :=
  (p.map (fun f => Term.app f x) (fun h => Step.appLeft x h)).trans
    (q.map (Term.app g) (fun h => Step.appRight g h))

theorem Steps.lam {S G A B} {t u : Term S (A :: G) B} (p : Steps t u) :
    Steps (.lam t) (.lam u) := p.map Term.lam (fun h => Step.lam h)

theorem Steps.renaming {S G D A} {t u : Term S G A} (p : Steps t u)
    (rho : Renaming G D) : Steps (rename rho t) (rename rho u) :=
  p.map (rename rho) (fun h => h.renaming rho)

theorem Steps.substitution {S G D A} {t u : Term S G A} (p : Steps t u)
    (sigma : Substitution S G D) : Steps (subst sigma t) (subst sigma u) :=
  p.map (subst sigma) (fun h => h.substitution sigma)

theorem substSteps {S G D A} (t : Term S G A) (sigma tau : Substitution S G D)
    (h : forall {B} (v : Var G B), Steps (sigma v) (tau v)) :
    Steps (subst sigma t) (subst tau t) := by
  induction t generalizing D with
  | var v => exact h v
  | const c ts => exact .refl _
  | app f x ih jh => exact (ih sigma tau h).app (jh sigma tau h)
  | lam b ih =>
    apply Steps.lam
    apply ih
    intro B v
    cases v with
    | here => exact .refl _
    | there v => exact (h v).renaming Var.there

theorem Steps.instantiation {S G A B} {b c : Term S (A :: G) B} {x y : Term S G A}
    (p : Steps b c) (q : Steps x y) : Steps (instantiate b x) (instantiate c y) := by
  apply (p.substitution (Substitution.single x)).trans
  apply substSteps
  intro C v
  cases v with
  | here => exact q
  | there v => exact .refl _

def StepCases {S G A} (t u : Term S G A) : Prop :=
  match t with
  | .var _ | .const _ _ => False
  | .lam b => (Exists fun c => Step b c /\ u = .lam c) \/ headEta b = some u
  | .app f x =>
      (Exists fun g => Step f g /\ u = .app g x) \/
      (Exists fun y => Step x y /\ u = .app f y) \/ headBeta f x = some u

theorem Step.view {S G A} {t u : Term S G A} (p : Step t u) : StepCases t u := by
  cases p with
  | beta b x => exact .inr (.inr rfl)
  | eta f => exact .inr (headEtaComplete f)
  | appLeft x h => exact .inl (.intro _ (.intro h rfl))
  | appRight f h => exact .inr (.inl (.intro _ (.intro h rfl)))
  | lam h => exact .inl (.intro _ (.intro h rfl))

theorem renameLambdaShape {S G D A} (t : Term S G A) (rho : Renaming G D) :
    match rename rho t with
    | .lam b => Exists fun c => t = .lam c /\ b = rename (rho.lift _) c
    | _ => True := by
  cases t with
  | var _ | const _ _ | app _ _ => trivial
  | lam b => exact .intro b (.intro rfl rfl)

/-- Lifting a renaming preserves the distinction between the bound argument
    and outer variables. It cannot create a new eta redex. -/
theorem reflectRenamedStep {S G D A} (t : Term S G A) (rho : Renaming G D)
    {u : Term S D A} (p : Step (rename rho t) u) :
    Exists fun v => Step t v /\ u = rename rho v := by
  induction t generalizing D with
  | var v => exact False.elim p.view
  | const c ts => exact False.elim p.view
  | @lam G A B b ih =>
    rcases p.view with inner | root
    . let .intro c hc := inner
      let .intro v hv := ih (rho.lift A) hc.1
      exact .intro (.lam v) (.intro (.lam hv.1) (by rw [hc.2, hv.2]; rfl))
    . rw [headEtaRename] at root
      cases e : headEta b with
      | none => simp only [e, Option.map_none] at root; cases root
      | some v =>
        simp only [e, Option.map_some, Option.some.injEq] at root
        refine .intro v (.intro ?_ root.symm)
        rw [headEtaSound e]
        exact .eta v
  | app f x ih jh =>
    rcases p.view with hf | hx | root
    . let .intro g hg := hf
      let .intro v hv := ih rho hg.1
      exact .intro (.app v x) (.intro (.appLeft x hv.1) (by rw [hg.2, hv.2]; rfl))
    . let .intro y hy := hx
      let .intro v hv := jh rho hy.1
      exact .intro (.app f v) (.intro (.appRight f hv.1) (by rw [hy.2, hv.2]; rfl))
    . have shape := renameLambdaShape f rho
      unfold headBeta at root
      split at root
      . rename_i other body eq
        rw [eq] at shape
        let .intro b hb := shape
        cases hb.1
        cases root
        refine .intro (instantiate b x) (.intro (.beta b x) ?_)
        rw [renameInstantiate, hb.2]
      . cases root

end Logic.HigherOrder.BetaEta
