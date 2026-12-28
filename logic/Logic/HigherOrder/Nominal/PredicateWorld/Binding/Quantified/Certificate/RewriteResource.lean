import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteRouting

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteDescent
open Skeleton ProducerDescent
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

theorem unitDrops {g a} (p : Tree .full h g a) (free : p.hasCut = false)
    (eq : demand a = unitDemand) (n : Nat) : Drops unitDemand n p.shape := by
  induction p generalizing n
  case rewrite e t ih =>
    unfold Drops
    rw [Tree.shape, expose]
    simp only [active, rank]
    exact .intro (ih free (e.demand_eq.trans eq) _).1 (Nat.mul_lt_mul_of_pos_left
      (ih free (e.demand_eq.trans eq) _).2 (by omega))
  case id =>
    simp only [Drops, Tree.shape, unitDemand, expose, commute, active, rank, Nat.mul_one]
    constructor
    . trivial
    . omega
  case factR => rw [demand_fact] at eq; cases congrArg Demand.plan eq
  case lolliR => cases congrArg Demand.plan eq
  all_goals
    rw [<- eq]
    exact exposeDrops _ free (fun no => no) _

/-- Exposure of a fact backed by a resource must finish a unit elimination.
    The internal cuts of this elimination have a fixed consumer shape. -/
def Payment (x y : Skeleton) := x.active = false /\ Exists fun n => y = .oneL (.facts n)

private theorem pay {g a} (p : Tree .full h g a) (one : demand a = unitDemand)
    (fp : p.shape.active = false) (n : Nat) :
    let t := cut p.shape (.oneL (.facts n))
    t.sweep.AllCuts Payment /\ rank t.sweep <= rank t := by
  dsimp only
  rw [cut_sweep_free fp rfl]
  cases p
  case cut => cases fp
  case factR => rw [demand_fact] at one; cases congrArg Demand.plan one
  case rewrite =>
    rename_i fs g a t e
    have drop := unitDrops t (t.shape_active.symm.trans fp) (e.demand_eq.trans one) fs.length
    refine .intro (.intro (.intro drop.1 (.intro n rfl)) (.intro (allCuts_of_inactive drop.1 _) trivial)) ?_
    exact Nat.succ_le_succ (Nat.add_le_add_right (Nat.le_of_lt drop.2) _)
  all_goals
    simp only [Tree.shape, interact, consume, produce, principal, active, Bool.or_eq_false_iff, rank] at fp |-
    constructor
    . first
        | exact trivial
        | exact .intro (.intro fp (.intro n rfl)) (.intro (allCuts_of_inactive fp _) trivial)
        | exact .intro (allCuts_of_inactive fp.1 _)
            (.intro (.intro fp.2 (.intro n rfl)) (.intro (allCuts_of_inactive fp.2 _) trivial))
        | exact .intro (.intro (.intro fp.1 (.intro n rfl)) (.intro (allCuts_of_inactive fp.1 _) trivial))
            (.intro (.intro fp.2 (.intro n rfl)) (.intro (allCuts_of_inactive fp.2 _) trivial))
        | exact .intro (.intro (Bool.or_eq_false_iff.mpr fp) (.intro n rfl))
            (.intro (.intro (allCuts_of_inactive fp.1 _) (allCuts_of_inactive fp.2 _)) trivial)
        | exact .intro (.intro rfl (.intro n rfl)) (.intro trivial trivial)
    . omega

theorem oneDemand {a d c g t} (q : Tree .full h g c) (ctx : g = a :: d)
    (same : q.shape = .oneL t) : demand a = unitDemand := by
  cases q <;> try cases same
  cases ctx
  rfl

private theorem maxBound {a b c d : Nat} (l : a <= c) (r : b <= d) : max a b <= max c d := by omega

private theorem sweepPay {g c} (p : Tree .full h g c) (ok : p.shape.AllCuts Payment) :
    p.shape.sweep.AllCuts Payment /\ rank p.shape.sweep <= rank p.shape := by
  induction p with
  | cut p q _ _ =>
    let .intro fp (.intro n form) := ok.1
    rw [Tree.shape, form]
    exact pay p (oneDemand q rfl form) fp n
  | tensorR p q l r | plusL p q l r | withR p q l r | lolliL p q l r =>
    let .intro left small := l ok.1
    let .intro right less := r ok.2
    exact .intro (.intro left right) (Nat.succ_le_succ (maxBound small less))
  | id | oneR | topR | zeroL | facts | absurdFacts => exact .intro trivial (Nat.le_refl _)
  | rewrite _ _ ih => exact .intro (ih ok).1 (Nat.mul_le_mul_left _ (ih ok).2)
  | _ => rename_i ih; exact .intro (ih ok).1 (Nat.succ_le_succ (ih ok).2)

/-- The proof applies to any number of sweeps of the active producer.
    Outer rewrites can wait until all the inner unit eliminations finish. -/
theorem paymentBound {g c} (p : Tree .full h g c) (ok : p.check = true)
    (payments : p.shape.AllCuts Payment) (fuel : Nat) :
    rank (p.reduce fuel).val.shape <= rank p.shape := by
  induction fuel generalizing p with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    rw [p.reduceSuccessor]
    have h1 := sweepPay p payments
    rw [<- p.shape_sweep ok] at h1
    exact Nat.le_trans (ih _ (p.sweepAccepted ok) h1.1) h1.2

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteDescent
