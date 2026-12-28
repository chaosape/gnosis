import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostElimination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RemainingCuts

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
open Value
variable {S : Signature} {N : List (Ty S.arity)}

def Within (n : Nat) (p q : Skeleton) := Bound (eval (.cut p q) (fun _ => empty)) n

theorem Bound.cover {x y n} (h : Bound x n) (c : Covers x y) : Bound y n :=
  fun i a => h _ (c i a)

/-- Any bound on an enclosing evaluation holds for every cut below it
    at neutral inputs. The two children of a cut need different proofs:
    the producer charge survives at the first input of the consumer. -/
theorem allCutsBound {m P G} {h : History S N P G} {g c}
    (p : Tree m h g c) {n e} (cap : Bound (eval p.shape e) n) :
    p.shape.AllCuts (Within n) := by
  induction p generalizing e with
  | id | oneR | topR | zeroL | facts | absurdFacts => trivial
  | exchange _ _ ih | derelict _ ih | allR _ ih | allL _ _ ih | exR _ _ ih
  | exL _ ih | allPredR _ ih | allPredL _ _ ih | blockR _ ih | blockL _ ih
  | factR _ _ ih => exact ih cap
  | cut p q ih jh =>
    have neutral := monotone (Tree.cut p q) (e := fun _ => empty) (f := e) (fun _ _ => bottom _)
    have inputs := cap.cover (accounts q (push (eval p.shape e) (skip p.shape.width e)))
    exact .intro (cap.cover (.of_le neutral)) (.intro (ih (inputs.cover (.left _ _))) (jh cap))
  | oneL _ ih | tensorL _ ih | withL1 _ ih | withL2 _ ih | promote _ ih
  | weaken _ ih | contract _ ih | factL _ _ ih | contractFact _ _ ih | rewrite _ _ ih =>
    exact ih (cap.cover (.right _ _))
  | tensorR _ _ ih jh | withR _ _ ih jh =>
    exact .intro (ih (cap.cover (.left _ _))) (jh (cap.cover (.right _ _)))
  | lolliR _ ih => exact ih (cap.cover (.right unit _))
  | lolliL _ _ ih jh =>
    have tail := cap.cover (.right (e 0) _)
    exact .intro (ih (tail.cover (.left _ _))) (jh (tail.cover (.right _ _)))
  | plusR1 _ ih => exact ih (cap.cover (.left _ empty))
  | plusR2 _ ih => exact ih (cap.cover (.right empty _))
  | plusL _ _ ih jh =>
    have both := cap.cover (.right (e 0) _)
    exact .intro (ih (e := push (project .left (e 0)) (skip 1 e)) (fun i a => both i (.inl a)))
      (jh (e := push (project .right (e 0)) (skip 1 e)) (fun i a => both i (.inr a)))
  | exPredR _ _ ih => exact ih (e := e) cap
  | exPredL _ ih =>
    have obs := cap.cover (.right (e 0) _)
    exact ih (e := push empty (skip 1 e)) (fun i a => obs i (.inl a))

/-- Each cut in the reduct has a strictly smaller neutral bound than
    the source at every environment. No decrease of the full output is
    required. A cut-free output satisfies this vacuously. -/
def LocalDecrease (p q : Skeleton) := forall e n, Bound (eval p e) n ->
  q.AllCuts (fun x y => Exists fun k => k < n /\ Within k x y)

theorem localOfFree (p : Skeleton) {q} (h : Skeleton.active q = false) :
    LocalDecrease p q := fun _ _ _ => Skeleton.allCuts_of_inactive h _

theorem localOfStrict {P G} {h : History S N P G} {g c}
    {p : Skeleton} (q : Tree .full h g c) (d : Decreases p q.shape) :
    LocalDecrease p q.shape := by
  intro e n cap
  let .intro k (.intro lt hk) := d.strict cap
  have cuts := allCutsBound q hk
  generalize q.shape = t at *
  clear d hk
  induction t <;> simp only [Skeleton.AllCuts] at *
  all_goals grind only

theorem LocalDecrease.plusL {l r u v : Skeleton}
    (a : LocalDecrease l u) (b : LocalDecrease r v) :
    LocalDecrease (.plusL l r) (.plusL u v) := by
  intro e n cap
  have both := cap.cover (.right (e 0) _)
  exact .intro (a (push (project .left (e 0)) (skip 1 e)) n (fun i k => both i (.inl k)))
    (b (push (project .right (e 0)) (skip 1 e)) n (fun i k => both i (.inr k)))

theorem LocalDecrease.withR {l r u v : Skeleton}
    (a : LocalDecrease l u) (b : LocalDecrease r v) :
    LocalDecrease (.withR l r) (.withR u v) := by
  intro e n cap
  exact .intro (a e n (cap.cover (.left _ _))) (b e n (cap.cover (.right _ _)))

/-- The cut used by an obstruction can have active operands. Each
    operand terminates in isolation. The pair cannot be handled by
    local decrease, even if the full-tree bound stays unchanged. -/
inductive Obstruction (S : Signature) (N : List (Ty S.arity)) : Prop where
  | cut {P G} {h : History S N P G} {g d a c}
      (p : Tree .full h g a) (q : Tree .full h (a :: d) c) :
      Candidates.CheckedTerminating p -> Candidates.CheckedTerminating q ->
      Not (MELL.Safe (.cut p.shape q.shape)) ->
      Not (LinearQuantifiedCuts.Fragment (.cut p.shape q.shape)) ->
      Not (LocalDecrease (.cut p.shape q.shape) (Skeleton.cut p.shape q.shape).sweep) ->
      Not (Terminates (.cut p q)) -> Obstruction S N

private theorem noObstruction (ok : Not (Obstruction S N)) (n : Nat) :
    forall {P G} {h : History S N P G} {g c} (p : Tree .full h g c),
      p.check = true -> Bound (eval p.shape (fun _ => empty)) n -> Terminates p := by
  induction n using Nat.strongRecOn with
  | ind n smaller =>
    intro P G h g c p ap cap
    apply terminates_of_allCuts (test := Within n) _ p ap (allCutsBound p cap)
    intro _ _ _ _ _ _ _ x y bound hx hy
    have ac := Bool.and_eq_true_iff.mpr (.intro hx.1 hy.1)
    by_cases boxed : MELL.Safe (.cut x.shape y.shape)
    . exact accessibleTerminates _ (MELL.accessible (.cut x y) ac boxed)
    by_cases linear : LinearQuantifiedCuts.Fragment (.cut x.shape y.shape)
    . exact accessibleTerminates _ (LinearQuantifiedCuts.accessible (.cut x y) ac linear)
    by_cases localStep : LocalDecrease (.cut x.shape y.shape) (Skeleton.cut x.shape y.shape).sweep
    . apply (nextTerminates_iff (p := .cut x y) (q := (Tree.cut x y).sweep.val) (.intro rfl rfl)).mp
      apply terminates_of_allCuts (test := fun u v => Exists fun k => k < n /\ Within k u v)
        _ _ ((Tree.cut x y).sweepAccepted ac)
      . rw [(Tree.cut x y).shape_sweep ac, Tree.shape]
        exact localStep _ _ bound
      . intro _ _ _ _ _ _ _ u v lt hu hv
        let .intro k (.intro hk hsmall) := lt
        exact smaller k hk (.cut u v) (Bool.and_eq_true_iff.mpr (.intro hu.1 hv.1)) hsmall
    apply Classical.byContradiction
    intro bad
    exact ok (.cut x y hx hy boxed linear localStep bad)

/-- A separate cost-based obstruction criterion for the full runner.
    This permits active operands and makes no blanket assumption about the
    effect of reducing both to cut-free trees before interaction. -/
theorem accessible_iff_noObstruction :
    (forall {P G} {h : History S N P G} {g c} (p : Tree .full h g c),
      p.check = true -> Acc Next p) <-> Not (Obstruction S N) := by
  constructor
  . intro all bad
    cases bad with
    | cut x y hx hy _ _ _ fail =>
      exact fail (accessibleTerminates _
        (all (.cut x y) (Bool.and_eq_true_iff.mpr (.intro hx.1 hy.1))))
  . intro ok _ _ _ _ _ p ap
    let .intro n cap := finite p
    exact terminatesAccessible _ (noObstruction ok n p ap cap)


/-- Compare a routed interaction at position i with the cost of plugging
    the producer into that position. This compares cuts branch by branch,
    even if the enclosing disjunction has unchanged cost. -/
def LocalRoute (p q : Skeleton) (i : Nat) :=
  forall e n, Bound (eval q (MELL.place i (eval p e) (skip p.width e))) n ->
    (p.consume q i).AllCuts (fun x y => Exists fun k => k < n /\ Within k x y)

namespace LocalRoute
open MELL

theorem atHead {p q : Skeleton} (hp : Not (p = .id)) :
    LocalRoute p q 0 <-> LocalDecrease (.cut p q) (p.interact q) := by
  have h : p.interact q = p.consume q 0 := by
    rw [Skeleton.interact.eq_def]
    split <;> grind
  simp only [LocalRoute, LocalDecrease, h, place_zero, eval]

theorem withR {p l r i} (left : LocalRoute p l i) (right : LocalRoute p r i) :
    LocalRoute p (.withR l r) i := by
  intro e n cap
  rw [Skeleton.consume.eq_def]
  exact .intro (left e n (cap.cover (.left _ _))) (right e n (cap.cover (.right _ _)))

theorem plusL {P G} {h : History S N P G} {g a} (p : Tree .full h g a) {l r i}
    (left : LocalRoute p.shape l (i+1)) (right : LocalRoute p.shape r (i+1)) :
    LocalRoute p.shape (.plusL l r) (i+1) := by
  apply atPlace g.length
  intro x e n cap
  simp only [eval, p.shape_width, placeEval, skipPlace, place_next, push, skip_one] at cap
  have both := cap.cover (.right x _)
  have cutL := left (place g.length (project .left x) e) n
  have cutR := right (place g.length (project .right x) e) n
  simp only [p.shape_width, placeEval, skipPlace, place_next] at cutL cutR
  rw [Skeleton.consume.eq_def]
  exact .intro (cutL (fun i hi => both i (.inl hi))) (cutR (fun i hi => both i (.inr hi)))

theorem exchange {P G} {h : History S N P G} {g a} (p : Tree .full h g a) {r q i}
    (inside : LocalRoute p.shape q (Route.pull r i).1) :
    LocalRoute p.shape (.exchange r q) i := by
  intro e n cap
  rw [Skeleton.consume.eq_def]
  have v := inside (route (.under g.length (r.pull i).2) e) n
  simp only [p.shape_width, skipUnder, underEval] at v
  simp only [eval, routePlace, p.shape_width] at cap
  exact v cap

end LocalRoute

namespace LocalRoute

variable {P G} {h : History S N P G} {g d t : Context S N P G}
  {a b c : Formula S N P G}

theorem principal (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (ap : p.check = true) (aq : q.check = true)
    (fp : p.hasCut = false) (fq : q.hasCut = false) (hp : Not (p.shape = .id))
    (fall : Decreases (.cut p.shape q.shape) (p.shape.interact q.shape)) :
    LocalRoute p.shape q.shape 0 := by
  have step := (Tree.cut p q).shape_sweep (Bool.and_eq_true_iff.mpr (.intro ap aq))
  rw [Tree.shape, Skeleton.cut_sweep_free (p.shape_active.trans fp) (q.shape_active.trans fq)] at step
  apply (atHead hp).mpr
  rw [<- step] at fall |-
  exact localOfStrict _ fall

theorem contract (p : Tree .full h g a) (q : Tree .full h (.bang a :: .bang a :: d) c)
    (ap : (Tree.promote p).check = true) (aq : q.check = true)
    (fp : p.hasCut = false) (fq : q.hasCut = false) :
    LocalRoute (Tree.promote p).shape (Tree.contract q).shape 0 :=
  principal (.promote p) (.contract q) ap aq fp fq (fun bad => by cases bad) (contraction p q)

theorem call (p : Tree .full h (a :: g) b) (q : Tree .full h d a) (r : Tree .full h (b :: t) c)
    (ap : p.check = true) (aq : (Tree.lolliL q r).check = true)
    (fp : p.hasCut = false) (fq : (Tree.lolliL q r).hasCut = false) :
    LocalRoute (Tree.lolliR p).shape (Tree.lolliL q r).shape 0 :=
  principal (.lolliR p) (.lolliL q r) ap aq fp fq (fun bad => by cases bad) (application p q r)

theorem derelict (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (ap : (Tree.promote p).check = true) (aq : q.check = true)
    (fp : p.hasCut = false) (fq : q.hasCut = false) :
    LocalRoute (Tree.promote p).shape (Tree.derelict q).shape 0 := by
  apply principal (.promote p) (.derelict q) ap aq fp fq (fun bad => by cases bad)
  intro e
  simp only [Tree.shape, Skeleton.interact, Skeleton.consume.eq_def, Skeleton.produce,
    Skeleton.principal, eval, Skeleton.width]
  exact MELL.through q (Nat.zero_lt_succ _) _ _ _

end LocalRoute

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
