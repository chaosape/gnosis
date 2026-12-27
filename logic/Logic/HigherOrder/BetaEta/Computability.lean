import Logic.HigherOrder.BetaEta.Accessibility

namespace Logic.HigherOrder.BetaEta

/-- A Kripke reducibility predicate. Function terms must act computably after
    every typed renaming, so the invariant remains usable under a new binder.
    Constructors denote opaque types; only an outer arrow has an action law. -/
def Computable {S : Signature} : {A : Ty S.arity} -> {G : List (Ty S.arity)} -> Term S G A -> Prop
  | .param i, _, _ => Fin.elim0 i
  | .base _, _, t => StronglyNormalizing t
  | .con _ _, _, t => StronglyNormalizing t
  | .arrow A _B, G, t => StronglyNormalizing t /\
      forall (D : List (Ty S.arity)) (rho : Renaming G D) (x : Term S D A),
        Computable x -> Computable (.app (rename rho t) x)

theorem Computable.sn {S G A} {t : Term S G A} (h : Computable t) : StronglyNormalizing t := by
  cases A with
  | param i => exact Fin.elim0 i
  | base _ | con _ _ => exact h
  | arrow _ _ => exact h.1

theorem Computable.rename {S G D A} {t : Term S G A} (h : Computable t)
    (rho : Renaming G D) : Computable (rename rho t) := by
  cases A with
  | param i => exact Fin.elim0 i
  | base _ | con _ _ => exact h.sn.rename rho
  | arrow A B =>
    refine .intro (h.1.rename rho) ?_
    intro E tau x hx
    simpa only [renameComposition] using h.2 E (fun v => tau (rho v)) x hx

theorem Computable.next {S G A} {t u : Term S G A} (h : Computable t) (p : Step t u) :
    Computable u := by
  induction A generalizing G with
  | param i => exact Fin.elim0 i
  | base _ | con _ _ ih => exact h.sn.next p
  | arrow A B ih jh =>
    refine .intro (h.1.next p) ?_
    intro D rho x hx
    exact jh (h.2 D rho x hx) (.appLeft x (p.renaming rho))

theorem Computable.steps {S G A} {t u : Term S G A} (h : Computable t) (p : Steps t u) :
    Computable u := by
  induction p with
  | refl _ => exact h
  | cons step rest ih => exact ih (h.next step)

theorem Computable.apply {S G A B} {f : Term S G (.arrow A B)} {x : Term S G A}
    (hf : Computable f) (hx : Computable x) : Computable (.app f x) := by
  simpa only [renameIdentity] using hf.2 G (fun v => v) x hx

def Neutral {S G A} (t : Term S G A) : Prop :=
  match t with
  | .lam _ => False
  | _ => True

theorem Neutral.rename {S G D A} {t : Term S G A} (h : Neutral t) (rho : Renaming G D) :
    Neutral (rename rho t) := by
  cases t with
  | var _ | const _ _ | app _ _ => trivial
  | lam _ => exact h

private theorem neutralHead {S G A B} {f : Term S G (.arrow A B)} (h : Neutral f) (x : Term S G A) :
    headBeta f x = none := by
  unfold headBeta
  split
  . exact False.elim h
  . rfl

/-- Saturation at neutral terms is the key reducibility-candidate property.
    Applications, including beta redexes, are neutral; lambdas are not. -/
theorem computableNeutral {S G A} (t : Term S G A) (neutral : Neutral t)
    (next : forall u, Step t u -> Computable u) : Computable t := by
  induction A generalizing G with
  | param i => exact Fin.elim0 i
  | base _ | con _ _ ih => exact Acc.intro t (fun u p => (next u p).sn)
  | arrow A B ih jh =>
    refine .intro (Acc.intro t (fun u p => (next u p).sn)) ?_
    intro D rho x hx
    suffices helper : forall y : Term S D A, StronglyNormalizing y -> Computable y ->
        Computable (.app (rename rho t) y) from helper x hx.sn hx
    intro y normal
    induction normal with
    | intro y ynext yih =>
      intro hy
      apply jh (.app (rename rho t) y) True.intro
      intro v step
      rcases step.view with hf | ha | root
      . let .intro f hf := hf
        let .intro u hu := reflectRenamedStep t rho hf.1
        rw [hf.2, hu.2]
        exact ((next u hu.1).rename rho).apply hy
      . let .intro a ha := ha
        rw [ha.2]
        exact yih a ha.1 (hy.next ha.1)
      . rw [neutralHead (neutral.rename rho) y] at root
        cases root

theorem computableVar {S G A} (v : Var G A) : Computable (Term.var (S := S) v) :=
  computableNeutral _ True.intro (fun _ p => False.elim p.view)

theorem computableConst {S G} (c : Nat) (types : Fin (S.parameters c) -> Ty S.arity) :
    Computable (Term.const (S := S) (G := G) c types) :=
  computableNeutral _ True.intro (fun _ p => False.elim p.view)

/-- Expansion of a computable beta contractum needs normalization of both
    subterms, since compatible reduction may work inside either one first. -/
theorem computableBeta {S G A B} (body : Term S (A :: G) B) (hb : StronglyNormalizing body) :
    forall x : Term S G A, StronglyNormalizing x -> Computable (instantiate body x) ->
      Computable (.app (.lam body) x) := by
  induction hb with
  | intro body bnext bih =>
    intro x hx
    induction hx with
    | intro x xnext xih =>
      intro root
      apply computableNeutral (.app (.lam body) x) True.intro
      intro v step
      rcases step.view with hf | ha | beta
      . let .intro f hf := hf
        rcases hf.1.view with inner | eta
        . let .intro b hb := inner
          rw [hf.2, hb.2]
          exact bih b hb.1 x (Acc.intro x xnext)
            (root.steps (Steps.instantiation (.single hb.1) (.refl x)))
        . rw [hf.2]
          rw [headEtaSound eta] at root
          change Computable (.app (instantiate (weaken A f) x) x) at root
          simpa only [instantiateWeaken] using root
      . let .intro y hy := ha
        rw [hy.2]
        exact xih y hy.1 (root.steps (Steps.instantiation (.refl body) (.single hy.1)))
      . simp only [headBeta, Option.some.injEq] at beta
        rw [<- beta]
        exact root

theorem computableLam {S G A B} (body : Term S (A :: G) B) (hb : StronglyNormalizing body)
    (action : forall (D : List (Ty S.arity)) (rho : Renaming G D) (x : Term S D A),
      Computable x -> Computable (instantiate (rename (rho.lift A) body) x)) :
    Computable (.lam body) := by
  refine .intro hb.lam ?_
  intro D rho x hx
  exact computableBeta _ (hb.rename (rho.lift A)) x hx.sn (action D rho x hx)

end Logic.HigherOrder.BetaEta
