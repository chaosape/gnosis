import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteResource

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteDescent
open Skeleton ProducerDescent
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Only identity expansion and contravariant function exposure remain
    outside the height argument. Any number of rewrites may surround them. -/
def Blocked (d : Demand) : Skeleton -> Prop
  | .rewrite _ p => Blocked d p
  | .id => Not (d.plan = .fact \/ d.plan = .same)
  | .lolliR _ => True
  | _ => False

/-- A producer may still contain the unit eliminations of resource-backed
    facts. Their entire execution stays below the original producer. -/
def Below (p x _ : Skeleton) := rank x < rank p /\ x.AllCuts Payment

private theorem tall {x : Skeleton} (n : Nat) : rank x <= rank (.rewrite n x) := by
  simpa only [rank, Nat.one_mul] using Nat.mul_le_mul_right (rank x) (show 1 <= 6*n+6 by omega)

private theorem lift {p x} (small : rank x < rank p) (clean : x.AllCuts Payment) :
    x.AllCuts (Below p) := by
  induction x with
  | cut x y l r =>
    have less : rank x < rank p := by simp only [rank] at small; omega
    exact .intro (.intro less clean.2.1)
      (.intro (l less clean.2.1) (r (by simp only [rank] at small; omega) clean.2.2))
  | rewrite n x ih => exact ih (Nat.lt_of_le_of_lt (tall n) small) clean
  | tensorR _ _ l r | plusL _ _ l r | lolliL _ _ l r | withR _ _ l r =>
    simp only [rank] at small
    exact .intro (l (by omega) clean.1) (r (by omega) clean.2)
  | id | oneR | topR | zeroL | facts | absurdFacts => trivial
  | _ => rename_i ih; exact ih (Nat.lt_of_succ_lt small) clean

theorem identityDrops (a : Formula S N P G) (ready : Not (Blocked (demand a) .id)) (n : Nat) :
    Drops (demand a) n .id := by
  cases a <;> simp [Blocked, demand] at ready
  case fixed f =>
    cases f <;> simp at ready
    all_goals
      simp only [Drops, demand, expose, commute, introduce, rewriteFact,
        (weaker _ _).1, (weaker _ _).2, active, rank, Nat.mul_one, true_and]
      omega

theorem belowExposure {g a} (t : Tree .full h g a) (free : t.hasCut = false)
    (ready : Not (Blocked (demand a) t.shape)) (n : Nat) :
    Below (.rewrite n t.shape) (expose (demand a) n t.shape) .id := by
  induction t generalizing n
  case id =>
    have d := identityDrops _ ready n
    exact .intro d.2 (allCuts_of_inactive d.1 _)
  case lolliR => exact (ready trivial).elim
  case rewrite e u ih =>
    rw [<- e.demand_eq] at ready
    rw [<- e.demand_eq, Tree.shape, expose]
    refine .intro ?_ (ih free ready _).2
    simp only [rank]
    exact Nat.mul_lt_mul_of_pos_left (ih free ready _).1 (by omega)
  case factR f u _ =>
    rw [demand_fact]
    have fu := u.shape_active.trans free
    refine .intro ?_ (.intro (.intro fu (.intro n rfl)) (.intro (allCuts_of_inactive fu _) trivial))
    simp only [Tree.shape, expose, commute, introduce, rewriteFact, rank, Nat.mul_add, Nat.mul_one]
    have large : rank u.shape <= (6*n+6) * rank u.shape := tall n
    omega
  all_goals
    have d := exposeDrops _ free (fun impossible => impossible) n
    exact .intro d.2 (allCuts_of_inactive d.1 _)

/-- Every immediate residual, including the internal payments of an active
    exposure, starts strictly below the original rewrite. -/
theorem belowInteraction {g d a c} (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    {n t} (shape : p.shape = .rewrite n t) (ready : Not (Blocked (demand a) t))
    (fp : p.hasCut = false) (aq : q.check = true) (fq : q.hasCut = false) :
    (p.shape.interact q.shape).AllCuts (Below p.shape) := by
  have bound : Below (.rewrite n t) (expose (demand a) n t) .id := by
    cases p with
    | rewrite e u =>
      simp only [Tree.shape] at shape
      injection shape with en et
      subst n t
      rw [<- e.demand_eq] at ready |-
      exact belowExposure u fp ready _
    | _ => cases shape
  rw [shape]
  apply route _ n t (by rw [<- Tree.shape_active, shape] at fp; exact fp) q .head _ aq fq
  intro r fr
  exact .intro bound (.intro (lift bound.1 bound.2) (allCuts_of_inactive fr _))

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteDescent
