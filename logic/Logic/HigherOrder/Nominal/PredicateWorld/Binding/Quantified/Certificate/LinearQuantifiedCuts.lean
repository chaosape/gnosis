import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.SweepShape

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace LinearQuantifiedCuts

/-- Multiplicative and additive rules, term and predicate quantifiers,
    exchange, identity and cut. Formula witnesses have no size restriction. -/
def Fragment : Skeleton -> Prop
  | .id | .oneR | .topR _ | .zeroL _ => True
  | .exchange _ p | .oneL p | .tensorL p | .lolliR p | .withL1 p | .withL2 p
  | .plusR1 p | .plusR2 p | .allR p | .allL p | .exR p | .exL p
  | .allPredR p | .allPredL p | .exPredR p | .exPredL p => Fragment p
  | .cut p q | .tensorR p q | .lolliL p q | .withR p q | .plusL p q =>
    Fragment p /\ Fragment q
  | _ => False

/-- Multiplicative rules budget for nested cuts, additive rules for two
    parallel branches. The constants pay for the exchanges in the runner. -/
private def cutCost (p q : Nat) := (p + 4) * (q + 4)
private def splitCost (p q : Nat) := (p + 10) * (q + 10)

def cost : Skeleton -> Nat
  | .cut p q => cutCost (cost p) (cost q)
  | .tensorR p q | .lolliL p q => splitCost (cost p) (cost q)
  | .withR p q | .plusL p q => cost p + cost q + 16
  | .exchange _ p => cost p + 1
  | .oneL p | .tensorL p | .lolliR p | .withL1 p | .withL2 p
  | .plusR1 p | .plusR2 p | .allR p | .allL p | .exR p | .exL p
  | .allPredR p | .allPredL p | .exPredR p | .exPredL p => cost p + 8
  | _ => 1

private inductive Connective where
  | one | top | zero | tensor | lolli | conj | plus | all | ex | allPred | exPred
  deriving DecidableEq

private def introduced : Skeleton -> Option Connective
  | .oneR => some .one
  | .topR _ => some .top
  | .tensorR _ _ => some .tensor
  | .lolliR _ => some .lolli
  | .withR _ _ => some .conj
  | .plusR1 _ | .plusR2 _ => some .plus
  | .allR _ => some .all
  | .exR _ => some .ex
  | .allPredR _ => some .allPred
  | .exPredR _ => some .exPred
  | _ => none

private def eliminated : Skeleton -> Option Connective
  | .oneL _ => some .one
  | .zeroL _ => some .zero
  | .tensorL _ => some .tensor
  | .lolliL _ _ => some .lolli
  | .withL1 _ | .withL2 _ => some .conj
  | .plusL _ _ => some .plus
  | .allL _ => some .all
  | .exL _ => some .ex
  | .allPredL _ => some .allPred
  | .exPredL _ => some .exPred
  | _ => none

private def Matched (p q : Skeleton) : Prop :=
  forall k, introduced p = some k -> eliminated q = some k

private def Bounded (p q out : Skeleton) := Fragment out /\ cost out <= cutCost (cost p) (cost q)
private def Strict (p q out : Skeleton) := cost out < cutCost (cost p) (cost q)

private def formulaConnective {P G} : Formula S N P G -> Option Connective
  | .fixed .one => some .one
  | .fixed .zero => some .zero
  | .fixed .top => some .top
  | .tensor _ _ => some .tensor
  | .lolli _ _ => some .lolli
  | .conj _ _ => some .conj
  | .plus _ _ => some .plus
  | .all _ _ => some .all
  | .ex _ _ => some .ex
  | .allPred _ _ => some .allPred
  | .exPred _ _ => some .exPred
  | _ => none

private theorem introSound {P G} {h : History S N P G} {g a} (p : Tree .full h g a)
    (k : Connective) (eq : introduced p.shape = some k) : formulaConnective a = some k := by
  cases p <;> simp_all [Tree.shape, introduced, formulaConnective]

/-- Expand the small weight polynomials. All residual monomials have
    nonnegative natural coefficients. -/
local macro "cost_arith" : tactic => `(tactic|
  (simp only [cutCost, splitCost, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
    Nat.mul_comm, Nat.mul_left_comm] at * <;> omega))

private theorem principal (p q : Skeleton) (hp : Fragment p) (hq : Fragment q)
    (right : introduced p = none -> p = .id) :
    Bounded p q (Skeleton.principal p q) /\
      (Matched p q -> Strict p q (Skeleton.principal p q)) := by
  rw [Skeleton.principal.eq_def]
  split <;> simp only [Fragment, Bounded, Strict, cost, Matched, introduced, eliminated] at *
  all_goals first
    | contradiction
    | solve
      | refine .intro (.intro (by grind) ?_) (fun _ => ?_) <;> cost_arith
    | skip
  refine .intro (.intro (.intro hp hq) (Nat.le_refl _)) ?_
  intro matched
  exfalso
  cases p <;> first
    | solve | have bad := right rfl; grind only
    | specialize matched _ rfl
  all_goals cases q <;> first | solve | cases matched | grind only

private theorem produced (d : Demand) (p q : Skeleton) (hp : Fragment p) (hq : Fragment q)
    (free : p.active = false) :
    Bounded p q (Skeleton.produce d p q) /\
      (Matched p q -> Strict p q (Skeleton.produce d p q)) := by
  cases p
  all_goals first
    | solve | simp only [Fragment, Skeleton.active] at hp free <;> contradiction
    | exact principal _ q hp hq (by intro no; first | rfl | cases no)
    | skip
  all_goals simp only [Skeleton.produce, Bounded, Fragment, Strict, cost] at *
  all_goals refine .intro (.intro (by grind) ?_) (fun _ => ?_) <;> cost_arith

private def Ready (p q : Skeleton) (i : Nat) : Prop :=
  match q with
  | .oneR | .cut _ _ => False
  | .oneL _ | .tensorL _ | .lolliL _ _ | .withL1 _ | .withL2 _ | .plusL _ _
  | .zeroL _ | .allL _ | .exL _ | .allPredL _ | .exPredL _ => i = 0 -> Matched p q
  | _ => True

private theorem atPrincipal (p q : Skeleton) (d : Demand) (hp : Fragment p) (hq : Fragment q)
    (free : p.active = false) (ready : Ready p q 0 -> Matched p q) :
    Bounded p q (Skeleton.produce d p q) /\ (Ready p q 0 -> Strict p q (Skeleton.produce d p q)) :=
  let pair := produced d p q hp hq free
  .intro pair.1 (fun ok => pair.2 (ready ok))

private theorem routed (p q : Skeleton) (i : Nat) (hp : Fragment p)
    (hq : Fragment q) (free : p.active = false) :
    Bounded p q (Skeleton.consume p q i) /\
      (Ready p q i -> Strict p q (Skeleton.consume p q i)) := by
  induction q generalizing i <;> rw [Skeleton.consume.eq_def]
  case' tensorR a b ia ib =>
    have leftBound (j : Nat) := Nat.mul_le_mul_right (cost b) (ia j hq.1).1.2
    have rightBound (j : Nat) := Nat.mul_le_mul_right (cost a) (ib j hq.2).1.2
  case' lolliL a b ia ib =>
    have leftBound (j : Nat) := Nat.mul_le_mul_right (cost b) (ia j hq.1).1.2
    have rightBound (j : Nat) := Nat.mul_le_mul_right (cost a) (ib j hq.2).1.2
  all_goals
    try simp only [Fragment] at hq
    try contradiction
    try dsimp only
    repeat' split
    first
    | exact atPrincipal _ _ _ hp hq free (fun legal => legal rfl)
    | skip
  all_goals try simp only [Bounded, Strict, Ready, Fragment, cost] at *
  all_goals simp only [cutCost, splitCost, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
    Nat.mul_comm, Nat.mul_left_comm] at * <;> grind only

private theorem typedReady {P G} {h : History S N P G} {g ds rest a c}
    (p : Tree .full h g a) (q : Tree .full h ds c)
    (i : Focus a ds rest) (free : q.hasCut = false) : Ready p.shape q.shape i.index := by
  cases q <;> first
    | exact True.intro
    | contradiction
    | cases i with
      | head => exact fun _ k eq => introSound p k eq
      | tail _ => exact fun bad => by cases bad

private theorem product_lt (n : Nat) (pos : 0 < n) {a b x y : Nat}
    (ax : a <= x) (by' : b <= y) (strict : a < x \/ b < y) :
    (a + n) * (b + n) < (x + n) * (y + n) := by
  cases strict with
  | inl less =>
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right less n)
      (by omega : 0 < b + n)) (Nat.mul_le_mul_left _ (Nat.add_le_add_right by' n))
  | inr less =>
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right ax n))
      (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right less n) (by omega))

private def Progress (p : Skeleton) : Prop :=
  Fragment p.sweep /\ cost p.sweep <= cost p /\ (p.active = true -> cost p.sweep < cost p)

private theorem cutProgress {P G} {h : History S N P G} {g d a c}
    (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (hp : Fragment p.shape) (hq : Fragment q.shape)
    (ih : Progress p.shape) (jh : Progress q.shape) : Progress (.cut p.shape q.shape) := by
  simp only [Progress, Skeleton.sweep, Skeleton.active, cost, true_implies]
  cases left : p.shape.active with
  | true =>
    simp only [ite_true, Fragment, cost]
    have lt := product_lt 4 (by decide) ih.2.1 (Nat.le_refl (cost q.shape))
      (.inl (ih.2.2 left))
    exact .intro (.intro ih.1 hq) (.intro (Nat.le_of_lt lt) lt)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases right : q.shape.active with
    | true =>
      simp only [ite_true, Fragment, cost]
      have lt := product_lt 4 (by decide) (Nat.le_refl (cost p.shape)) jh.2.1
        (.inr (jh.2.2 right))
      exact .intro (.intro hp jh.1) (.intro (Nat.le_of_lt lt) lt)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have route := routed p.shape q.shape 0 hp hq left
      have legal := typedReady p q Focus.head (q.shape_active.symm.trans right)
      split
      next =>
        have lt : cost q.shape < cutCost (cost p.shape) (cost q.shape) := by cost_arith
        exact .intro hq (.intro (Nat.le_of_lt lt) lt)
      next => exact .intro route.1.1 (.intro route.1.2 (route.2 legal))

private theorem progress {P G} {h : History S N P G} {g a}
    (p : Tree .full h g a) (ok : Fragment p.shape) : Progress p.shape := by
  induction p with
  | cut p q ih jh => exact cutProgress p q ok.1 ok.2 (ih ok.1) (jh ok.2)
  | _ =>
    simp only [Tree.shape, Progress, Skeleton.sweep, cost, Skeleton.active, Fragment,
      Bool.or_eq_true, Bool.false_eq_true, false_implies, and_true, true_and] at *
    all_goals try contradiction
    all_goals first
      | solve | grind only
      | refine .intro (by grind) (.intro ?_ ?_)
        . exact Nat.mul_le_mul (Nat.add_le_add_right (by grind) 10)
            (Nat.add_le_add_right (by grind) 10)
        . intro active
          exact product_lt 10 (by decide) (by grind) (by grind) (by grind)

private theorem finished {P G} {h : History S N P G} {g a}
    (fuel : Nat) (p : Tree .full h g a) (ap : p.check = true) (ok : Fragment p.shape)
    (enough : cost p.shape <= fuel) : (p.reduce fuel).val.hasCut = false := by
  cases active : p.hasCut with
  | false => rw [p.reduceCutFree fuel active]; exact active
  | true =>
    have move := progress p ok
    have lt := move.2.2 (p.shape_active.trans active)
    cases fuel with
    | zero => omega
    | succ n =>
      rw [p.reduceSuccessor]
      apply finished n _ (p.sweepAccepted ap)
      . rw [p.shape_sweep ap]
        exact move.1
      . rw [p.shape_sweep ap]
        omega
termination_by fuel

/-- A computable fuel bound for every accepted tree in the fragment. The
    runner returns an accepted cut-free certificate of the same sequent. -/
theorem eliminateCutsWithin_cost {P G} {h : History S N P G} {g a}
    (p : Tree .full h g a) (ap : p.check = true) (ok : Fragment p.shape) :
    Exists fun q => p.eliminateCutsWithin (cost p.shape) = some q :=
  (eliminateCutsWithinSome_iff p _).mpr (.intro ap (finished _ p ap ok (Nat.le_refl _)))

theorem accessible {P G} {h : History S N P G} {g a}
    (p : Tree .full h g a) (ap : p.check = true) (ok : Fragment p.shape) :
    Acc Next p :=
  terminatesAccessible p (.intro _ (finished _ p ap ok (Nat.le_refl _)))

end LinearQuantifiedCuts
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
