import Logic.HigherOrder.BetaEta.StrongNormalization

namespace Logic.HigherOrder.BetaEta

def Join {S G A} (t u : Term S G A) : Prop :=
  Exists fun v => Steps t v /\ Steps u v

theorem Join.symm {S G A} {t u : Term S G A} (h : Join t u) : Join u t := by
  let .intro v hv := h
  exact .intro v (.intro hv.2 hv.1)

theorem Join.app {S G A B} {f g : Term S G (.arrow A B)} {x y : Term S G A}
    (h : Join f g) (k : Join x y) : Join (.app f x) (.app g y) := by
  let .intro a ha := h
  let .intro b hb := k
  exact .intro (.app a b) (.intro (ha.1.app hb.1) (ha.2.app hb.2))

theorem Join.lam {S G A B} {t u : Term S (A :: G) B} (h : Join t u) : Join (.lam t) (.lam u) := by
  let .intro v hv := h
  exact .intro (.lam v) (.intro hv.1.lam hv.2.lam)

theorem joinRefl {S G A} (t : Term S G A) : Join t t :=
  .intro t (.intro (.refl t) (.refl t))

private theorem instantiateEta {S G A B} (f : Term S G (.arrow A B)) (x : Term S G A) :
    instantiate (.app (weaken A f) (.var .here)) x = .app f x := by
  change Term.app (instantiate (weaken A f) x) x = _
  rw [instantiateWeaken]

private theorem instantiateLift {S G A B} (b : Term S (A :: G) B) :
    instantiate (rename (Renaming.lift A Var.there) b) (.var .here) = b := by
  rw [instantiate, substRename]
  have eq : (fun {C} (v : Var (A :: G) C) =>
      Substitution.single (Term.var (S := S) (G := A :: G) .here)
        (Renaming.lift A Var.there v)) = (fun {C} (v : Var (A :: G) C) => Term.var v) := by
    funext C v
    cases v <;> rfl
  rw [eq, substIdentity]

/-- Root beta versus a compatible step. If the function eta-contracts, the
    two branches coincide. Reducing the argument may duplicate its steps. -/
private theorem betaPeak {S G A B} (b : Term S (A :: G) B) (x : Term S G A)
    {u : Term S G B} (p : Step (.app (.lam b) x) u) : Join (instantiate b x) u := by
  rcases p.view with func | arg | root
  . let .intro f hf := func
    rcases hf.1.view with inner | eta
    . let .intro c hc := inner
      rw [hf.2, hc.2]
      exact .intro (instantiate c x) (.intro
        (Steps.instantiation (.single hc.1) (.refl x)) (.single (.beta c x)))
    . rw [hf.2, headEtaSound eta, instantiateEta]
      exact joinRefl _
  . let .intro y hy := arg
    rw [hy.2]
    exact .intro (instantiate b y) (.intro
      (Steps.instantiation (.refl b) (.single hy.1)) (.single (.beta b y)))
  . simp only [headBeta, Option.some.injEq] at root
    rw [<- root]
    exact joinRefl _

/-- Root eta versus a compatible step. A beta step in the body is the
    critical overlap; instantiating the lifted binder returns its old body. -/
private theorem etaPeak {S G A B} (f : Term S G (.arrow A B))
    {u : Term S G (.arrow A B)}
    (p : Step (.lam (.app (weaken A f) (.var .here))) u) : Join f u := by
  rcases p.view with inner | root
  . let .intro b hb := inner
    rcases hb.1.view with func | arg | beta
    . let .intro g hg := func
      let .intro v hv := reflectRenamedStep f Var.there hg.1
      rw [hb.2, hg.2, hv.2]
      exact .intro v (.intro (.single hv.1) (.single (.eta v)))
    . let .intro y hy := arg
      exact False.elim hy.1.view
    . have shape := renameLambdaShape f (Var.there (B := A))
      unfold headBeta at beta
      split at beta
      . rename_i other body eq
        change rename Var.there f = .lam body at eq
        rw [eq] at shape
        let .intro c hc := shape
        cases hc.1
        simp only [Option.some.injEq] at beta
        rw [hb.2, <- beta, hc.2, instantiateLift]
        exact joinRefl _
      . cases beta
  . rw [headEtaComplete] at root
    cases root
    exact joinRefl _

theorem localConfluence {S G A} {t u v : Term S G A} (p : Step t u) (q : Step t v) : Join u v := by
  induction p with
  | beta b x => exact betaPeak b x q
  | eta f => exact etaPeak f q
  | @appLeft G A B f g x p ih =>
    rcases q.view with func | arg | root
    . let .intro k hk := func
      rw [hk.2]
      exact (ih hk.1).app (joinRefl x)
    . let .intro y hy := arg
      rw [hy.2]
      exact .intro (.app g y) (.intro (.single (.appRight g hy.1)) (.single (.appLeft y p)))
    . unfold headBeta at root
      split at root
      . cases root
        exact (betaPeak _ x (.appLeft x p)).symm
      . cases root
  | @appRight G A B f x y p ih =>
    rcases q.view with func | arg | root
    . let .intro g hg := func
      rw [hg.2]
      exact .intro (.app g y) (.intro (.single (.appLeft y hg.1)) (.single (.appRight g p)))
    . let .intro z hz := arg
      rw [hz.2]
      exact (joinRefl f).app (ih hz.1)
    . unfold headBeta at root
      split at root
      . cases root
        exact (betaPeak _ x (.appRight _ p)).symm
      . cases root
  | @lam G A B b c p ih =>
    rcases q.view with inner | root
    . let .intro d hd := inner
      rw [hd.2]
      exact (ih hd.1).lam
    . have eq := headEtaSound root
      rw [eq] at p
      exact (etaPeak _ (.lam p)).symm

/-- Newman's argument applied to the independently proved accessibility
    predicate. Local confluence alone would not justify this result. -/
theorem confluence {S G A} {t u v : Term S G A} (p : Steps t u) (q : Steps t v) : Join u v := by
  induction strongNormalization t generalizing u v with
  | intro t next ih =>
    cases p with
    | refl _ => exact .intro v (.intro q (.refl v))
    | @cons t a u first rest =>
      cases q with
      | refl _ => exact .intro u (.intro (.refl u) (.cons first rest))
      | @cons t b v second tail =>
        let .intro c hc := localConfluence first second
        let .intro d hd := ih a first rest hc.1
        let .intro e he := ih b second tail hc.2
        let .intro w hw := ih a first (hc.1.trans hd.2) (hc.1.trans he.2)
        exact .intro w (.intro (hd.1.trans hw.1) (he.1.trans hw.2))

end Logic.HigherOrder.BetaEta
