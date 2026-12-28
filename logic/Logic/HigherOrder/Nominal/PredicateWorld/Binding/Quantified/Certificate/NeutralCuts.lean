import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ZeroConsume
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.SweepShape

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace NeutralCuts

/-- The principal branch ends at a hypothesis, zero or an explicit
    contradiction. A left implication may take any cut-free argument. -/
def Head : Skeleton -> Prop
  | .id | .zeroL _ | .absurdFacts _ _ => True
  | .exchange _ p | .oneL p | .tensorL p | .withL1 p | .withL2 p
  | .derelict p | .weaken p | .contract p | .allL p | .allPredL p
  | .factL p | .contractFact p | .exL p | .exPredL p | .blockL _ p => Head p
  | .lolliL p q => p.active = false /\ Head q
  | .plusL p q => Head p /\ Head q
  | _ => False

private def depth : Skeleton -> Nat
  | .exchange _ p | .oneL p | .tensorL p | .withL1 p | .withL2 p
  | .derelict p | .weaken p | .contract p | .allL p | .allPredL p
  | .factL p | .contractFact p | .exL p | .exPredL p | .blockL _ p
  | .lolliL _ p => depth p + 1
  | .plusL p q => max (depth p) (depth q) + 1
  | _ => 1

private theorem depth_pos (p : Skeleton) : 0 < depth p := by cases p <;> simp [depth]

private theorem head_free {p : Skeleton} (hp : Head p) : p.active = false := by
  induction p <;> simp_all [Head, Skeleton.active]

def Only : Skeleton -> Prop
  | .cut p q => Head p /\ Only q
  | .tensorR p q | .lolliL p q | .withR p q | .plusL p q => Only p /\ Only q
  | .exchange _ p | .oneL p | .tensorL p | .lolliR p | .withL1 p | .withL2 p
  | .plusR1 p | .plusR2 p | .promote _ p | .derelict p | .weaken p
  | .contract p | .allR p | .allL p | .exR p | .exL p | .allPredR p
  | .allPredL p | .exPredR p | .exPredL p | .blockR _ p | .blockL _ p
  | .factR p | .factL p | .contractFact p | .rewrite _ p => Only p
  | .oneR | .id | .topR _ | .zeroL _ | .facts _ | .absurdFacts _ _ => True

/-- Branches sweep in parallel. Each delegated cut spends one left rule
    on its producer's principal branch. -/
private def time : Skeleton -> Nat
  | .cut p q => time q + depth p
  | .tensorR p q | .lolliL p q | .withR p q | .plusL p q => max (time p) (time q)
  | .exchange _ p | .oneL p | .tensorL p | .lolliR p | .withL1 p | .withL2 p
  | .plusR1 p | .plusR2 p | .promote _ p | .derelict p | .weaken p
  | .contract p | .allR p | .allL p | .exR p | .exL p | .allPredR p
  | .allPredL p | .exPredR p | .exPredL p | .blockR _ p | .blockL _ p
  | .factR p | .factL p | .contractFact p | .rewrite _ p => time p
  | .oneR | .id | .topR _ | .zeroL _ | .facts _ | .absurdFacts _ _ => 0

private theorem ofFree {p : Skeleton} (free : p.active = false) :
    Only p /\ time p = 0 := by
  induction p <;> simp_all [Only, time, Skeleton.active, Bool.or_eq_false_iff]

private def Within (k : Nat) (p : Skeleton) := Only p /\ time p < k

private theorem produced (d : Demand) {p : Skeleton} (hp : Head p) (q : Skeleton)
    (free : q.active = false) : Within (depth p) (Skeleton.produce d p q) := by
  have q0 := ofFree free
  cases p <;> simp only [Head] at hp <;> try contradiction
  all_goals simp only [Skeleton.produce, Skeleton.principal, Within, depth, Only, time]
  all_goals grind [ofFree]

private theorem noTags {p : Skeleton} (hp : Head p) : p.reusableTags = none := by
  cases p <;> simp_all [Head, Skeleton.reusableTags]

private theorem pureRoute {p : Skeleton} (hp : Head p) (build : Nat -> Skeleton) (n i : Nat)
    (free : (build n).active = false) : Within (depth p) (Skeleton.pure p build n i) := by
  have other : Skeleton.pure p build n i =
      Skeleton.produce (.mk .fact .id) p (.exchange (.front i) (build n)) := by
    cases p <;> simp_all [Head, Skeleton.pure]
  rw [other]
  exact produced _ hp _ free

private theorem duplicateRoute {p : Skeleton} (hp : Head p) (q : Skeleton)
    (free : q.active = false) : Within (depth p) (Skeleton.duplicateFact p q) := by
  have other : Skeleton.duplicateFact p q =
      Skeleton.produce (.mk .fact .id) p (.contractFact q) := by
    cases p <;> simp_all [Head, Skeleton.duplicateFact]
  rw [other]
  exact produced _ hp _ free

private theorem blockRoute {p : Skeleton} (hp : Head p) (block : Nat -> Skeleton -> Skeleton)
    (q : Skeleton) (n i : Nat) (free : (block n q).active = false) :
    Within (depth p) (Skeleton.generic block p q n i) := by
  have other : Skeleton.generic block p q n i = Skeleton.produce
      (.mk .nabla (.blockR 1 .id)) p (.exchange (.front i) (block n q)) := by
    cases p <;> simp_all [Head, Skeleton.generic]
  rw [other]
  exact produced _ hp _ free

set_option maxHeartbeats 800000 in
/-- A zero-left traversal witnesses that the selected occurrence never
    reaches an empty context. Its branches follow the same consumer indices. -/
private theorem routed {p : Skeleton} (hp : Head p) (q : Skeleton) (i : Nat)
    (free : q.active = false) (valid : (Skeleton.consume (.zeroL 0) q i).active = false) :
    Within (depth p) (Skeleton.consume p q i) := by
  have positive := depth_pos p
  have zeroTags : (Skeleton.zeroL 0).reusableTags = none := rfl
  have p0 := ofFree (head_free hp)
  induction q generalizing i <;> rw [Skeleton.consume.eq_def] at valid |-
  all_goals
    try simp only [noTags hp, zeroTags, Skeleton.width] at *
    repeat' split
  all_goals
    try simp_all only [Skeleton.active, Bool.or_eq_false_iff,
      Bool.true_eq_false, ite_true, ite_false, Nat.reduceAdd]
    first
    | apply produced _ hp <;> simp_all only [Skeleton.active, Bool.or_eq_false_iff]
    | apply pureRoute hp <;> first | assumption | rfl
    | apply duplicateRoute hp; assumption
    | apply blockRoute hp <;> assumption
    | skip
  all_goals try simp only [Within, Only, time, Nat.max_lt] at *
  all_goals grind only [ofFree]

private def Progress (p : Skeleton) : Prop :=
  Only p.sweep /\ time p.sweep <= time p /\ (p.active = true -> time p.sweep < time p)

private theorem cutProgress {P G} {h : History S N P G} {g d a c}
    (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (hp : Head p.shape) (ih : Progress q.shape) : Progress (.cut p.shape q.shape) := by
  simp only [Progress, Skeleton.sweep, head_free hp, Bool.false_eq_true, ite_false,
    Skeleton.active, time, true_implies]
  cases active : q.shape.active with
  | true =>
    have lt := ih.2.2 active
    simp only [ite_true, time, Only, hp, ih.1, and_self, true_and]
    omega
  | false =>
    simp only [Bool.false_eq_true, ite_false, (ofFree active).2, Nat.zero_add]
    have valid := q.zeroConsumeInactive 0 Focus.head (q.shape_active.symm.trans active)
    have route := routed hp q.shape 0 active valid
    split
    next =>
      have q0 := ofFree active
      have pos := depth_pos p.shape
      grind
    next => exact .intro route.1 (.intro (Nat.le_of_lt route.2) route.2)

private theorem progress {P G} {h : History S N P G} {g a}
    (p : Tree .full h g a) (ok : Only p.shape) : Progress p.shape := by
  induction p with
  | cut p q _ ih => exact cutProgress p q ok.1 (ih ok.2)
  | _ =>
    simp only [Tree.shape, Progress, Skeleton.sweep, Skeleton.active, time, Only,
      Bool.or_eq_true, Bool.false_eq_true, false_implies, and_true, true_and] at *
    all_goals grind [ofFree]

theorem accessible {P G} {h : History S N P G} {g a}
    (p : Tree .full h g a) (accepted : p.check = true) (ok : Only p.shape) :
    Acc Next p := by
  apply Acc.intro p
  intro q step
  have decreases := progress p ok
  have shape : q.shape = p.shape.sweep := by rw [step.2, p.shape_sweep accepted]
  have smaller : time q.shape < time p.shape := by
    rw [shape]
    exact decreases.2.2 (p.shape_active.trans step.1)
  exact accessible q (step.accepted accepted) (by rw [shape]; exact decreases.1)
termination_by time p.shape

/-- Left rules ending in a hypothesis, zero, or contradiction consume
    every accepted terminating continuation, regardless of its conclusion. -/
theorem cutTerminates {P G} {h : History S N P G} {g d a c}
    (p : Tree .full h g a) (hp : Head p.shape) (ap : p.check = true)
    (q : Tree .full h (a :: d) c) (aq : q.check = true) (finite : Terminates q) :
    Terminates (.cut p q) := by
  let .intro n done := finite
  apply (cutReduceRightTerminates_iff p q n (terminatesOfCutFree p
    (p.shape_active.symm.trans (head_free hp)))).mp
  exact accessibleTerminates _ (accessible _ (Bool.and_eq_true_iff.mpr
    (.intro ap (q.reduceAccepted n aq))) (.intro hp
    (ofFree ((q.reduce n).val.shape_active.trans done)).1))

end NeutralCuts
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
