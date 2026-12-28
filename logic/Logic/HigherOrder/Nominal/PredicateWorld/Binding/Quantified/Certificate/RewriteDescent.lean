import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ProducerDescent

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteDescent
open Skeleton ProducerDescent
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Stop at the first constructor under a stack of rewrites. Identity can
    expand at an arbitrary type. Function and resource-backed fact exposure
    create active cuts, so neither is justified by the height argument. -/
def Deferred : Skeleton -> Prop
  | .rewrite _ p => Deferred p
  | .id | .lolliR _ | .factR _ => True
  | _ => False

theorem weaker (n : Nat) (t : Skeleton) :
    (weakenList (List.replicate n false) t).active = t.active /\
    rank (weakenList (List.replicate n false) t) = rank t + n := by
  induction n with
  | zero => exact .intro rfl rfl
  | succ n ih => exact .intro ih.1 (congrArg Nat.succ ih.2)

private theorem copied (n : Nat) (t : Skeleton) :
    (contractList (List.replicate n false) t).active = t.active /\
    rank (contractList (List.replicate n false) t) = rank t + 5*n := by
  induction n generalizing t with
  | zero => simp [contractList]
  | succ n ih =>
    simp only [List.replicate_succ, contractList, Bool.false_eq_true, ite_false,
      active, rank, (ih _).1, (ih _).2, true_and]
    omega

private theorem timesMax (w x y : Nat) : w * max x y = max (w*x) (w*y) := by
  cases Nat.le_total x y with
  | inl le => rw [Nat.max_eq_right le, Nat.max_eq_right (Nat.mul_le_mul_left w le)]
  | inr le => rw [Nat.max_eq_left le, Nat.max_eq_left (Nat.mul_le_mul_left w le)]

def Drops (d : Demand) (n : Nat) (p : Skeleton) :=
  (expose d n p).active = false /\ rank (expose d n p) < rank (.rewrite n p)

private theorem nested {d n p} (step : Drops d n p) (k : Nat) : Drops d k (.rewrite n p) := by
  exact .intro step.1 (Nat.mul_lt_mul_of_pos_left step.2 (show 0 < 6*k+6 by omega))

set_option maxHeartbeats 1500000 in
/-- The demand used here is computed from the actual result formula. In
    particular a nested rewrite is exposed using that same demand. -/
theorem exposeDrops {g a} (p : Tree .full h g a) (free : p.hasCut = false)
    (ready : Not (Deferred p.shape)) (n : Nat) : Drops (demand a) n p.shape := by
  induction p generalizing n
  case cut => cases free
  case rewrite e p ih =>
    rw [<- e.demand_eq]
    exact nested (ih free ready _) _
  case id | lolliR | factR => exact (ready trivial).elim
  case' facts => rw [demand_fact]
  case' lolliL p q _ _ =>
    have bound : rank p.shape <= (6*n+6) * rank p.shape := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (rank p.shape) (show 1 <= 6*n+6 by omega)
  all_goals
    simp only [Drops, Tree.shape, demand, expose, commute, introduce, rewriteFact,
      (copied _ _).1, (copied _ _).2, (weaker _ _).1, (weaker _ _).2, active, rank,
      Tree.shape_active, Tree.hasCut, Bool.or_eq_false_iff, Nat.mul_add, Nat.mul_one, timesMax] at free |-
    constructor
    . first | exact free | rfl | simp_all only [Bool.or_eq_false_iff, and_self, and_true]
    . omega

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteDescent
