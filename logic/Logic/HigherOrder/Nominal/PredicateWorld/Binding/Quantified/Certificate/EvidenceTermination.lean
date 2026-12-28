import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.EvidenceRouting

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
namespace EvidenceCost
open Skeleton
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

private structure Progress (p : Skeleton) : Prop where
  only : Only p.sweep
  decrease : work p.sweep + (if p.active then 1 else 0) <= work p
  preserved : forall i, demand p.sweep i <= demand p i

private theorem cutProgress {g d a c} (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (ok : q.check = true) {m} (producer : p.shape = .facts (m+1)) (ih : Progress q.shape) :
    Progress (.cut p.shape q.shape) := by
  rw [producer]
  cases live : q.shape.active with
  | true =>
    have step : (cut (.facts (m+1)) q.shape).sweep = .cut (.facts (m+1)) q.shape.sweep := by
      simp [sweep, active, live]
    constructor <;> rw [step]
    . exact .intro (.intro m rfl) (.intro trivial ih.only)
    . have desc := ih.decrease
      have head := ih.preserved 0
      simp only [work, active, live, ite_true] at desc |-
      omega
    . intro j; rw [demand, demand]; split <;> exact ih.preserved _
  | false =>
    have step := cut_sweep_free (p := .facts (m+1)) rfl live
    let .intro only (.intro bounded inherited) := route p q producer ok (q.shape_active.symm.trans live)
    constructor <;> rw [step]
    . exact only
    . change work (consume (.facts (m+1)) q.shape 0) + 1 <= work q.shape + demand q.shape 0 + 1
      omega
    . intro j
      apply Nat.le_trans (inherited j)
      simp only [origin, Route.skipAt, demand, width]
      grind

private theorem sweepWidth {g c} (p : Tree .full h g c) (ok : p.check = true) :
    p.shape.sweep.width = p.shape.width := by
  rw [<- p.shape_sweep ok, Tree.shape_width, Tree.shape_width]

private theorem parallel {p q : Skeleton} (l : Progress p) (r : Progress q) :
    max (work p.sweep) (work q.sweep) + (if p.active || q.active then 1 else 0) <=
      max (work p) (work q) := by
  have left := l.decrease
  have right := r.decrease
  cases hp : p.active <;> cases hq : q.active <;>
    simp only [hp, hq, Bool.false_or, Bool.true_or, Bool.false_eq_true, ite_false, ite_true] at left right |-
  all_goals first
    | omega
    | have := work_free hp; omega
    | have := work_free hq; omega

private theorem progress {g c} (p : Tree .full h g c) (ok : p.check = true) (supported : Only p.shape) :
    Progress p.shape := by
  induction p with
  | cut p q _ ih =>
    let .intro m shape := supported.1
    have aq := (Bool.and_eq_true_iff.mp ok).2
    exact cutProgress p q aq shape (ih aq supported.2.2)
  | tensorR p q l r | lolliL p q l r | plusL p q l r | withR p q l r =>
    let .intro ap aq := Bool.and_eq_true_iff.mp ok
    have left := l ap supported.1
    have right := r aq supported.2
    refine .mk (.intro left.only right.only) (parallel left right) ?_
    intro i
    simp only [Tree.shape, sweep, demand, sweepWidth p ap]
    repeat' split
    all_goals first
      | exact Nat.le_refl _
      | exact left.preserved _
      | exact right.preserved _
      | have := left.preserved i; have := right.preserved i; omega
  | id | oneR | zeroL | topR | facts | absurdFacts =>
    exact .mk trivial (Nat.le_refl _) (fun _ => Nat.le_refl _)
  | _ =>
    rename_i ih
    have step := ih (by first | exact ok | exact (Bool.and_eq_true_iff.mp ok).2) supported
    refine .mk step.only step.decrease ?_
    intro i
    simp only [Tree.shape, sweep, demand]
    first
      | exact step.preserved _
      | split
        . first | exact Nat.le_refl _ | have first := step.preserved 0; have second := step.preserved 1; omega
        . exact step.preserved _

/-- Every sweep in this fragment consumes one unit of the initial bound.
    The consumer can use every rule of the calculus. -/
theorem terminatesWithin {g c} (p : Tree .full h g c) (ok : p.check = true) (supported : Only p.shape)
    (fuel : Nat) (budget : work p.shape <= fuel) : (p.reduce fuel).val.hasCut = false := by
  induction fuel generalizing p with
  | zero =>
    have desc := (progress p ok supported).decrease
    rw [Tree.shape_active] at desc
    cases live : p.hasCut with
    | false => exact live
    | true => rw [live, ite_eq_left rfl] at desc; omega
  | succ n ih =>
    cases live : p.hasCut with
    | false => rw [p.reduceCutFree _ live]; exact live
    | true =>
      have step := progress p ok supported
      rw [p.reduceSuccessor]
      apply ih _ (p.sweepAccepted ok)
      . rw [p.shape_sweep ok]; exact step.only
      . rw [p.shape_sweep ok]
        have desc := step.decrease
        rw [Tree.shape_active, live, ite_eq_left rfl] at desc
        omega

theorem cutTerminates {g d a c} (p : Tree .full h g a) {n} (evidence : p.shape = .facts n)
    (ap : p.check = true) (q : Tree .full h (a :: d) c) (aq : q.check = true) (finite : Terminates q) :
    Terminates (.cut p q) := by
  cases n with
  | zero =>
    apply ClosedValueCuts.cutTerminates p _ ap q aq finite
    rw [evidence]
    exact .evidence
  | succ m =>
    let .intro fuel free := finite
    have fp : p.hasCut = false := by rw [<- Tree.shape_active, evidence]; rfl
    apply (cutReduceRightTerminates_iff p q fuel (terminatesOfCutFree _ fp)).mp
    let t := (q.reduce fuel).val
    have freeT := t.shape_active.trans free
    have ok := Bool.and_eq_true_iff.mpr (.intro ap (q.reduceAccepted fuel aq))
    refine .intro _ (terminatesWithin (.cut p t) ok ?_ _ (Nat.le_refl _))
    exact .intro (.intro m evidence) (.intro (only_free (p.shape_active.trans fp)) (only_free freeT))

end EvidenceCost

/-- Open checked equational evidence is orthogonal to every accepted
    terminating consumer, even when later cuts duplicate its assumptions. -/
theorem Candidates.Saturated.evidenceMember {S : Signature} {N : List (Ty S.arity)}
    {P G} {h : History S N P G} {g a} (x : Candidates.Saturated h a)
    (p : Tree .full h g a) {n} (shape : p.shape = .facts n) (ok : p.check = true) : x.predicate p :=
  x.closed _ (.intro ok (fun q test => EvidenceCost.cutTerminates p shape ok q test.1.1 test.1.2))

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
