import Lucifer.HigherOrder.Reduction

namespace Lucifer.HigherOrder

/-- Simultaneous compatible beta reduction, including reflexive steps.
    Parallel reduction is a proof device; the executable strategy is reduce. -/
inductive Parallel {S : Signature} : {G : List (Ty S.arity)} -> {A : Ty S.arity} ->
    Term S G A -> Term S G A -> Prop where
  | var {G A} (v : Var G A) : Parallel (.var v) (.var v)
  | const {G} (c : Nat) (types : Fin (S.parameters c) -> Ty S.arity) :
      Parallel (Term.const (G := G) c types) (.const c types)
  | app {G A B} {f g : Term S G (.arrow A B)} {x y : Term S G A} :
      Parallel f g -> Parallel x y -> Parallel (.app f x) (.app g y)
  | lam {G A B} {t u : Term S (A :: G) B} : Parallel t u -> Parallel (.lam t) (.lam u)
  | beta {G A B} {t u : Term S (A :: G) B} {x y : Term S G A} :
      Parallel t u -> Parallel x y -> Parallel (.app (.lam t) x) (instantiate u y)

theorem Parallel.refl {S G A} (t : Term S G A) : Parallel t t := by
  induction t with
  | var v => exact .var v
  | const c types => exact .const c types
  | app f x ih jh => exact .app ih jh
  | lam body ih => exact .lam ih

theorem Parallel.renaming {S G D A} {t u : Term S G A} (p : Parallel t u)
    (rho : Renaming G D) : Parallel (rename rho t) (rename rho u) := by
  induction p generalizing D with
  | var v => exact .var _
  | const c types => exact .const c types
  | app _ _ ih jh => exact .app (ih rho) (jh rho)
  | lam _ ih => exact .lam (ih (rho.lift _))
  | beta _ _ ih jh =>
    simp only [rename, renameInstantiate]
    exact .beta (ih (rho.lift _)) (jh rho)

theorem Parallel.substitution {S G D A} {t u : Term S G A} (p : Parallel t u)
    (sigma tau : Substitution S G D)
    (h : forall {B} (v : Var G B), Parallel (sigma v) (tau v)) :
    Parallel (subst sigma t) (subst tau u) := by
  induction p generalizing D with
  | var v => exact h v
  | const c types => exact .const c types
  | app _ _ ih jh => exact .app (ih sigma tau h) (jh sigma tau h)
  | lam _ ih =>
    apply Parallel.lam
    apply ih
    intro B v
    cases v with
    | here => exact .var _
    | there v => exact (h v).renaming Var.there
  | beta _ _ ih jh =>
    simp only [subst, substInstantiate]
    apply Parallel.beta
    . apply ih
      intro B v
      cases v with
      | here => exact .var _
      | there v => exact (h v).renaming Var.there
    . exact jh sigma tau h

theorem Parallel.instantiation {S G A B} {t u : Term S (A :: G) B} {x y : Term S G A}
    (p : Parallel t u) (q : Parallel x y) : Parallel (instantiate t x) (instantiate u y) := by
  apply p.substitution
  intro C v
  cases v with
  | here => exact q
  | there v => exact .var v

/-- Contract every beta redex visible in the source, including redexes
    underneath a binder. Redexes newly exposed by this pass may remain. -/
def develop {S G A} : Term S G A -> Term S G A
  | .var v => .var v
  | .const c types => .const c types
  | .lam body => .lam (develop body)
  | .app f x => match f with
    | .lam body => instantiate (develop body) (develop x)
    | other => .app (develop other) (develop x)

private theorem lamTarget {S G A} {t u : Term S G A} (p : Parallel t u) :
    match t with
    | .lam body => Exists fun b => u = .lam b /\ Parallel body b
    | _ => True := by
  cases p with
  | var _ => trivial
  | const _ _ => trivial
  | app _ _ => trivial
  | lam h => exact .intro _ (.intro rfl h)
  | beta _ _ => trivial

theorem Parallel.triangle {S G A} {t u : Term S G A} (p : Parallel t u) :
    Parallel u (develop t) := by
  induction p with
  | var v => exact .var v
  | const c types => exact .const c types
  | lam p ih => exact .lam ih
  | beta p q ih jh => exact ih.instantiation jh
  | app p q ih jh =>
    unfold develop
    split
    . let .intro b hb := lamTarget p
      cases hb.1
      let .intro c hc := lamTarget ih
      cases hc.1
      exact .beta hc.2 jh
    . exact .app ih jh

theorem Parallel.diamond {S G A} {t u v : Term S G A} (p : Parallel t u) (q : Parallel t v) :
    Exists fun w => Parallel u w /\ Parallel v w :=
  .intro (develop t) (.intro p.triangle q.triangle)

inductive Closure {X : Type} (R : X -> X -> Prop) : X -> X -> Prop where
  | refl (x : X) : Closure R x x
  | cons {x y z} : R x y -> Closure R y z -> Closure R x z

theorem Closure.single {X : Type} {R : X -> X -> Prop} {x y} (h : R x y) : Closure R x y :=
  .cons h (.refl y)

theorem Closure.trans {X : Type} {R : X -> X -> Prop} {x y z}
    (p : Closure R x y) (q : Closure R y z) : Closure R x z := by
  induction p with
  | refl _ => exact q
  | cons h _ ih => exact .cons h (ih q)

theorem Closure.map {X Y : Type} {R : X -> X -> Prop} {T : Y -> Y -> Prop}
    (f : X -> Y) (h : forall {x y}, R x y -> T (f x) (f y)) {x y}
    (p : Closure R x y) : Closure T (f x) (f y) := by
  induction p with
  | refl _ => exact .refl _
  | cons step _ ih => exact .cons (h step) ih

abbrev BetaSteps {S G A} := Closure (@Step S G A)
abbrev ParallelSteps {S G A} := Closure (@Parallel S G A)

private theorem parallelStrip {S G A} {t u v : Term S G A}
    (p : Parallel t u) (q : ParallelSteps t v) :
    Exists fun w => ParallelSteps u w /\ Parallel v w := by
  induction q generalizing u with
  | refl t => exact .intro u (.intro (.refl u) p)
  | cons first rest ih =>
    let .intro z hz := p.diamond first
    let .intro w hw := ih hz.2
    exact .intro w (.intro (.cons hz.1 hw.1) hw.2)

theorem parallelConfluence {S G A} {t u v : Term S G A}
    (p : ParallelSteps t u) (q : ParallelSteps t v) :
    Exists fun w => ParallelSteps u w /\ ParallelSteps v w := by
  induction p generalizing v with
  | refl t => exact .intro v (.intro q (.refl v))
  | cons first rest ih =>
    let .intro z hz := parallelStrip first q
    let .intro w hw := ih hz.1
    exact .intro w (.intro hw.1 (.cons hz.2 hw.2))

theorem Step.parallel {S G A} {t u : Term S G A} (p : Step t u) : Parallel t u := by
  induction p with
  | beta body x => exact .beta (.refl body) (.refl x)
  | appLeft x _ ih => exact .app ih (.refl x)
  | appRight f _ ih => exact .app (.refl f) ih
  | lam _ ih => exact .lam ih

theorem Parallel.betaSteps {S G A} {t u : Term S G A} (p : Parallel t u) : BetaSteps t u := by
  induction p with
  | var v => exact .refl _
  | const c types => exact .refl _
  | @app G A B f g x y p q ih jh =>
    exact (ih.map (fun f => Term.app f x) (fun h => Step.appLeft x h)).trans
      (jh.map (Term.app g) (fun h => Step.appRight g h))
  | lam p ih => exact ih.map Term.lam (fun h => .lam h)
  | @beta G A B t u x y p q ih jh =>
    have body := (ih.map Term.lam (fun h => Step.lam h)).map
      (fun f => Term.app f x) (fun h => Step.appLeft x h)
    have arg := jh.map (Term.app (.lam u)) (fun h => Step.appRight (.lam u) h)
    exact body.trans (arg.trans (.single (.beta u y)))

theorem parallelStepsToBeta {S G A} {t u : Term S G A} (p : ParallelSteps t u) : BetaSteps t u := by
  induction p with
  | refl t => exact .refl t
  | cons step rest ih => exact step.betaSteps.trans ih

theorem betaConfluence {S G A} {t u v : Term S G A} (p : BetaSteps t u) (q : BetaSteps t v) :
    Exists fun w => BetaSteps u w /\ BetaSteps v w := by
  have pp := p.map id (fun h => Step.parallel h)
  have qq := q.map id (fun h => Step.parallel h)
  let .intro w hw := parallelConfluence pp qq
  exact .intro w (.intro (parallelStepsToBeta hw.1) (parallelStepsToBeta hw.2))

theorem BetaNormal.noFurtherSteps {S G A} {t u : Term S G A} (normal : BetaNormal t)
    (steps : BetaSteps t u) : t = u := by
  cases steps with
  | refl _ => rfl
  | cons step rest => exact False.elim (normal _ step)

theorem betaNormalUnique {S G A} {t u v : Term S G A} (p : BetaSteps t u) (q : BetaSteps t v)
    (hu : BetaNormal u) (hv : BetaNormal v) : u = v := by
  let .intro w hw := betaConfluence p q
  exact (hu.noFurtherSteps hw.1).trans (hv.noFurtherSteps hw.2).symm

theorem normalizeFuelSteps {S G A} (n : Nat) (t : Term S G A) :
    BetaSteps t (normalizeFuel n t).term := by
  induction n generalizing t with
  | zero => exact .refl t
  | succ n ih =>
    cases e : reduce t with
    | none => simpa only [normalizeFuel, e] using Closure.refl (R := Step) t
    | some u => simpa only [normalizeFuel, e] using Closure.cons (reduceSound t e) (ih u)

theorem normalizeFuelFinished_iff {S G A} (n : Nat) (t : Term S G A) :
    (normalizeFuel n t).finished = true <-> BetaNormal (normalizeFuel n t).term := by
  induction n generalizing t with
  | zero =>
    simpa only [normalizeFuel, Option.isNone_iff_eq_none] using reduceNone_iff t
  | succ n ih =>
    cases e : reduce t with
    | none =>
      simp only [normalizeFuel, e]
      exact .intro (fun _ => (reduceNone_iff t).mp e) (fun _ => True.intro)
    | some u => simpa only [normalizeFuel, e] using ih u

/-- Two completed runs return the same syntax regardless of fuel budget. -/
theorem normalizeFuelUnique {S G A} (n m : Nat) (t : Term S G A)
    (hn : (normalizeFuel n t).finished = true) (hm : (normalizeFuel m t).finished = true) :
    (normalizeFuel n t).term = (normalizeFuel m t).term :=
  betaNormalUnique (normalizeFuelSteps n t) (normalizeFuelSteps m t)
    ((normalizeFuelCorrect n t).2 hn) ((normalizeFuelCorrect m t).2 hm)

end Lucifer.HigherOrder
