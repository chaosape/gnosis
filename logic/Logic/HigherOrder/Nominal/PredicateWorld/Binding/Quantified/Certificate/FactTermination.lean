import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteBound
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.UnitTermination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.EvidenceTermination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FactTermination
open Skeleton ProducerDescent RewriteDescent
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Unit cuts spend the original resource once. Duplicating the resulting
    closed evidence is already covered. All other cuts still observe a
    fact, with a strictly smaller producer even after internal unit cuts. -/
private def Child (p x y : Skeleton) :=
  (Exists fun t => y = .oneL t) \/ x = .facts 0 \/ (Below p x y /\ AtFact y 0)

private theorem payments {p x : Skeleton} (pay : x.AllCuts Payment) : x.AllCuts (Child p) := by
  induction x <;> simp only [AllCuts] at pay |-
  case cut =>
    rename_i l r
    let .intro n yn := pay.1.2
    exact .intro (.inl (.intro _ yn)) (.intro (l pay.2.1) (r pay.2.2))
  case tensorR | lolliL | plusL | withR =>
    rename_i l r
    exact .intro (l pay.1) (r pay.2)
  all_goals first | trivial | (rename_i ih; exact ih pay)

private theorem factReady {g a} (v : Tree .full h g a) (goal : demand a = factDemand) :
    Not (Blocked (demand a) v.shape) := by
  induction v
  case rewrite e t ih =>
    rw [<- e.demand_eq] at goal |-
    exact ih goal
  case id => rw [goal]; exact fun no => no (.inl rfl)
  case lolliR => cases congrArg Demand.plan goal
  all_goals exact fun no => no

private theorem delegated {g a} (v : Tree .full h g a) (goal : demand a = factDemand)
    (fv : v.shape.active = false) (notFacts : Not (Exists fun n => v.shape = .facts n)) (y : Skeleton) (fy : y.active = false) (fact : AtFact y 0) :
    (produce factDemand v.shape y).AllCuts (Child v.shape) := by
  have less {x p : Skeleton} (free : x.active = false) (smaller : rank x < rank p) :
      (cut x y).AllCuts (Child p) :=
    .intro (.inr (.inr (.intro (.intro smaller (allCuts_of_inactive free _)) fact)))
      (.intro (allCuts_of_inactive free _) (allCuts_of_inactive fy _))
  cases v
  case cut => cases fv
  case facts => exact (notFacts (.intro _ rfl)).elim
  case id => exact allCuts_of_inactive fy _
  case zeroL | absurdFacts => trivial
  case rewrite =>
    rename_i fs g a t e
    have same := e.demand_eq.trans goal
    have lower := belowExposure t (t.shape_active.symm.trans fv) (factReady t same) fs.length
    rw [same] at lower
    exact .intro (.inr (.inr (.intro lower fact))) (.intro (payments lower.2) (allCuts_of_inactive fy _))
  case factR =>
    exact .intro (.inl (.intro _ rfl)) (.intro (allCuts_of_inactive fv _)
      (.intro (.inr (.inl rfl)) (.intro trivial (allCuts_of_inactive fy _))))
  case plusL =>
    let .intro l s := Bool.or_eq_false_iff.mp fv
    exact .intro (less l (by simp [Tree.shape, rank]; omega)) (less s (by simp [Tree.shape, rank]; omega))
  case lolliL =>
    let .intro l s := Bool.or_eq_false_iff.mp fv
    exact .intro (allCuts_of_inactive l _) (less s (by simp [Tree.shape, rank]; omega))
  all_goals try solve | simp [factDemand, demand] at goal
  all_goals exact less (by exact fv) (by simp [Tree.shape, rank])

private theorem requests {g a} (v : Tree .full h g a) (goal : demand a = factDemand)
    (fv : v.shape.active = false) (notFacts : Not (Exists fun n => v.shape = .facts n)) :
    Requests (Child v.shape) v.shape := by
  constructor
  . intro build n i free fact
    have pos : AtFact (.exchange (.front i) (build n)) 0 := by
      change AtFact _ ((Route.front i).pull 0).1
      rw [Route.front_at_zero]
      exact fact
    have base := delegated v goal fv notFacts (.exchange (.front i) (build n)) (free _) pos
    generalize shape : v.shape = z at notFacts fv base |-
    cases z <;> try exact base
    case facts => exact (notFacts (.intro _ rfl)).elim
    case factR => exact .intro (.inl (.intro _ rfl)) (.intro (allCuts_of_inactive fv _)
      (allCuts_of_inactive (free _) _))
  . intro q free
    have base := delegated v goal fv notFacts (.contractFact q) free rfl
    generalize shape : v.shape = z at notFacts fv base |-
    cases z <;> try exact base
    case facts => exact (notFacts (.intro _ rfl)).elim
    case factR =>
      exact .intro (.inl (.intro _ rfl)) (.intro (allCuts_of_inactive fv _)
        (.intro (.inr (.inl rfl)) (.intro trivial
          (.intro (.inr (.inl rfl)) (.intro trivial (allCuts_of_inactive free _))))))
  . intro bs q i free same
    have tags : v.shape.reusableTags = none := by
      cases v <;> try rfl
      case facts => exact (notFacts (.intro _ rfl)).elim
      case promote => cases congrArg Demand.plan goal
    rw [consume.eq_def]
    simp only [tags, same]
    apply delegated v goal fv notFacts (.exchange (.front i) (.promote bs q)) free
    change AtFact _ ((Route.front i).pull 0).1
    rw [Route.front_at_zero]
    exact same

private theorem oneFormula {a : Formula S N P G} (one : demand a = unitDemand) :
    a = .fixed .one := by
  cases a <;> simp [demand, unitDemand] at one
  case fixed b => cases b <;> simp_all

private theorem bounded (n : Nat) :
    forall {P G} {h : History S N P G} {g d a c}
      (p : Tree .full h g a) (q : Tree .full h (a :: d) c),
      rank p.shape = n -> demand a = factDemand -> p.check = true -> q.check = true ->
      p.hasCut = false -> q.hasCut = false -> Terminates (.cut p q) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro _ _ _ _ _ a _ p q eq goal ap aq fp fq
    by_cases evidence : Exists fun n => p.shape = .facts n
    . let .intro _ shape := evidence
      exact EvidenceCost.cutTerminates p shape ap q aq (terminatesOfCutFree q fq)
    have fp0 := p.shape_active.trans fp
    have route : Dispatch (Child p.shape) p.shape (demand a) := by
      rw [goal]
      exact .fact (requests p goal fp0 evidence)
    have cuts : (p.shape.interact q.shape).AllCuts (Child p.shape) := by
      unfold interact
      split
      . exact allCuts_of_inactive (q.shape_active.trans fq) _
      . exact routeSelected _ _ fp0 q .head route aq fq
    have ac := Bool.and_eq_true_iff.mpr (.intro ap aq)
    apply (nextTerminates_iff (p := .cut p q) (q := (Tree.cut p q).sweep.val) (.intro rfl rfl)).mp
    apply terminates_of_allCuts (test := Child p.shape) _ _ ((Tree.cut p q).sweepAccepted ac)
    . rw [(Tree.cut p q).shape_sweep ac, Tree.shape, cut_sweep_free fp0 (q.shape_active.trans fq)]
      exact cuts
    . intro _ _ _ _ _ _ _ x y smaller hx hy
      rcases smaller with unit | closed | next
      . let .intro _ form := unit
        cases oneFormula (oneDemand y rfl form)
        exact UnitTermination.cutTerminates x y hx hy
      . exact EvidenceCost.cutTerminates x closed hx.1 y hy.1 hy.2
      . let .intro i fx := hx.2
        let .intro j fy := hy.2
        apply (cutReduceLeftTerminates_iff x y i).mp
        apply (cutReduceRightTerminates_iff _ y j (terminatesOfCutFree _ fx)).mp
        have lt := Nat.lt_of_le_of_lt (paymentBound x hx.1 next.1.2 i) next.1.1
        exact ih _ (by rw [<- eq]; exact lt) _ _ rfl (factAt y .head hy.1 next.2)
          (x.reduceAccepted i hx.1) (y.reduceAccepted j hy.1) fx fy

theorem cutTerminates {g d c} (f : Equational.Fact S N G) (p : Tree .full h g (.fact f))
    (q : Tree .full h (.fact f :: d) c) (hp : Candidates.CheckedTerminating p) (hq : Candidates.CheckedTerminating q) :
    Terminates (.cut p q) := by
  let .intro i fp := hp.2
  let .intro j fq := hq.2
  apply (cutReduceLeftTerminates_iff p q i).mp
  apply (cutReduceRightTerminates_iff _ q j (terminatesOfCutFree _ fp)).mp
  exact bounded _ _ _ rfl (demand_fact f) (p.reduceAccepted i hp.1) (q.reduceAccepted j hq.1) fp fq

theorem member_iff {g} (f : Equational.Fact S N G) (x : Candidates.Saturated h (.fact f))
    (p : Tree .full h g (.fact f)) : x.predicate p <-> Candidates.CheckedTerminating p :=
  .intro (x.membersTerminate _) (fun hp => x.closed _ (.intro hp.1 (fun q hq => cutTerminates f p q hp hq.1)))

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FactTermination
