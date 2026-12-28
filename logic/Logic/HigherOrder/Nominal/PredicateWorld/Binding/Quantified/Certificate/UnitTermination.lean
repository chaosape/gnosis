import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteResource

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.UnitTermination
open Skeleton ProducerDescent RewriteDescent
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

private def SmallerUnit (p x y : Skeleton) :=
  rank x < rank p /\ x.active = false /\ y.active = false /\ Exists fun t => y = .oneL t

/-- The only possible observation at one is oneL. A delegation through
    the producer preserves that observation at a strictly lower rank. -/
private theorem unitLeft {g a} (p : Tree .full h g a) (one : demand a = unitDemand)
    (fp : p.shape.active = false) (r : Skeleton) (fr : r.active = false) :
    (produce unitDemand p.shape (.oneL r)).AllCuts (SmallerUnit p.shape) := by
  have less {x y : Skeleton} (fx : x.active = false) (lt : rank x < rank y) :
      (cut x (.oneL r)).AllCuts (SmallerUnit y) :=
    .intro (.intro lt (.intro fx (.intro fr (.intro r rfl))))
      (.intro (allCuts_of_inactive fx _) (allCuts_of_inactive fr _))
  cases p
  case cut => cases fp
  case factR | facts => rw [demand_fact] at one; cases congrArg Demand.plan one
  case rewrite =>
    rename_i fs g a t e
    have drop := unitDrops t (t.shape_active.symm.trans fp) (e.demand_eq.trans one) fs.length
    exact less drop.1 drop.2
  case id | oneR => exact allCuts_of_inactive fr _
  case zeroL | absurdFacts => trivial
  case plusL =>
    let .intro l s := Bool.or_eq_false_iff.mp fp
    exact .intro (less l (by simp [Tree.shape, rank]; omega)) (less s (by simp [Tree.shape, rank]; omega))
  case lolliL =>
    let .intro l s := Bool.or_eq_false_iff.mp fp
    exact .intro (allCuts_of_inactive l _) (less s (by simp [Tree.shape, rank]; omega))
  all_goals try solve | simp [unitDemand, demand] at one
  all_goals exact less (by exact fp) (by simp [Tree.shape, rank])

private theorem bounded (n : Nat) :
    forall {P G} {h : History S N P G} {g d a c}
      (p : Tree .full h g a) (q : Tree .full h (a :: d) c),
      rank p.shape = n -> demand a = unitDemand -> p.check = true -> q.check = true ->
      p.hasCut = false -> q.hasCut = false -> Terminates (.cut p q) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro _ _ _ _ _ a _ p q eq one ap aq fp fq
    have fp0 := p.shape_active.trans fp
    have route : Dispatch (SmallerUnit p.shape) p.shape (demand a) := by
      rw [one]
      exact .unit (unitLeft p one fp0)
    have cuts : (p.shape.interact q.shape).AllCuts (SmallerUnit p.shape) := by
      unfold interact
      split
      . exact allCuts_of_inactive (q.shape_active.trans fq) _
      . exact routeSelected _ _ fp0 q .head route aq fq
    have ac := Bool.and_eq_true_iff.mpr (.intro ap aq)
    apply (nextTerminates_iff (p := .cut p q) (q := (Tree.cut p q).sweep.val) (.intro rfl rfl)).mp
    apply terminates_of_allCuts (test := SmallerUnit p.shape) _ _ ((Tree.cut p q).sweepAccepted ac)
    . rw [(Tree.cut p q).shape_sweep ac, Tree.shape, cut_sweep_free fp0 (q.shape_active.trans fq)]
      exact cuts
    . intro _ _ _ _ _ _ _ x y smaller hx hy
      let .intro lt (.intro fx (.intro fy (.intro t form))) := smaller
      exact ih _ (by rw [<- eq]; exact lt) x y rfl (oneDemand y rfl form) hx.1 hy.1
        (x.shape_active.symm.trans fx) (y.shape_active.symm.trans fy)

theorem cutTerminates {g d c} (p : Tree .full h g (.fixed .one))
    (q : Tree .full h (.fixed .one :: d) c) (hp : Candidates.CheckedTerminating p) (hq : Candidates.CheckedTerminating q) :
    Terminates (.cut p q) := by
  let .intro i fp := hp.2
  let .intro j fq := hq.2
  apply (cutReduceLeftTerminates_iff p q i).mp
  apply (cutReduceRightTerminates_iff _ q j (terminatesOfCutFree _ fp)).mp
  exact bounded _ _ _ rfl rfl (p.reduceAccepted i hp.1) (q.reduceAccepted j hq.1) fp fq

/-- At one the pole already determines every saturated candidate.
    This only concerns a single cut, with no future supplies into captures. -/
theorem member_iff {g} (x : Candidates.Saturated h (.fixed .one))
    (p : Tree .full h g (.fixed .one)) : x.predicate p <-> Candidates.CheckedTerminating p :=
  .intro (x.membersTerminate _) (fun hp => x.closed _ (.intro hp.1 (fun q hq => cutTerminates p q hp hq.1)))

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.UnitTermination
