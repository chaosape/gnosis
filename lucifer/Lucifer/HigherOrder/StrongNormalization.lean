import Lucifer.HigherOrder.Computability

namespace Lucifer.HigherOrder

/-- The fundamental reducibility lemma. The substitution may change the
    context, and every image must be computable at its original simple type. -/
theorem computableSubstitution {S G D A} (t : Term S G A) (sigma : Substitution S G D)
    (images : forall {B} (v : Var G B), Computable (sigma v)) : Computable (subst sigma t) := by
  induction t generalizing D with
  | var v => exact images v
  | const c types => exact computableConst c types
  | app f x ih jh => exact (ih sigma images).apply (jh sigma images)
  | @lam G A B body ih =>
    apply computableLam
    . apply Computable.sn
      apply ih
      intro C v
      cases v with
      | here => exact computableVar _
      | there v => exact (images v).rename Var.there
    . intro E rho x hx
      simp only [instantiate, renameSubst, substComposition]
      apply ih
      intro C v
      cases v with
      | here => exact hx
      | there v =>
        change Computable (instantiate (rename (rho.lift A) (weaken A (sigma v))) x)
        rw [renameWeaken, instantiateWeaken]
        exact (images v).rename rho

theorem computableTerm {S G A} (t : Term S G A) : Computable t := by
  have h := computableSubstitution t (S := S) Term.var (fun v => computableVar v)
  simpa only [substIdentity] using h

/-- Every well-typed term is strongly normalizing for compatible beta
    reduction, including reductions under lambdas and in unused arguments. -/
theorem strongNormalization {S G A} (t : Term S G A) : StronglyNormalizing t :=
  (computableTerm t).sn

theorem betaWellFounded {S G A} : WellFounded (fun u t : Term S G A => Step t u) :=
  .intro strongNormalization

/-- Every run of the existing strategy has a sufficient finite fuel budget. -/
theorem sufficientFuel {S G A} (t : Term S G A) :
    Exists fun n => (normalizeFuel n t).finished = true := by
  induction strongNormalization t with
  | intro t next ih =>
    cases e : reduce t with
    | none => exact .intro 0 (by simp only [normalizeFuel, e, Option.isNone_none])
    | some u =>
      let .intro n hn := ih u (reduceSound t e)
      exact .intro (n + 1) (by simpa only [normalizeFuel, e] using hn)

end Lucifer.HigherOrder
