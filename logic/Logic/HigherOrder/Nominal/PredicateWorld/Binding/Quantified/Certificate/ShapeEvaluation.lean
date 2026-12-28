import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TransportLaws

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- A complete execution of the guarded sweep, with its exact final shape. -/
def Skeleton.Evaluates (p result : Skeleton) : Prop :=
  Exists fun n => p.run n = result /\ result.active = false

namespace Skeleton

theorem sweep_inactive {p : Skeleton} (free : p.active = false) : p.sweep = p := by
  induction p <;> simp_all [active, sweep, Bool.or_eq_false_iff]

private theorem run_inactive {p : Skeleton} (free : p.active = false) (n : Nat) :
    p.run n = p := by cases n <;> simp [run, free]

theorem run_succ (p : Skeleton) (n : Nat) : p.run (n+1) = p.sweep.run n := by
  cases h : p.active with
  | true => simp [run, h]
  | false => rw [sweep_inactive h, run_inactive h, run_inactive h]

private theorem run_add (p : Skeleton) (n m : Nat) : p.run (n+m) = (p.run n).run m := by
  induction n generalizing p with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add, run_succ, run_succ, ih]

theorem run_stable {p r : Skeleton} {n} (atN : p.run n = r)
    (free : r.active = false) (m : Nat) : p.run (n+m) = r := by
  rw [run_add, atN, run_inactive free]

theorem Evaluates.unique {p a b : Skeleton} (ha : p.Evaluates a) (hb : p.Evaluates b) :
    a = b := by
  let .intro n hn := ha
  let .intro m hm := hb
  have left := run_stable hn.1 hn.2 m
  have right := run_stable hm.1 hm.2 n
  rw [Nat.add_comm n m] at left
  exact left.symm.trans right

theorem Evaluates.free {p r : Skeleton} (e : p.Evaluates r) : r.active = false :=
  e.elim (fun _ h => h.2)

theorem Evaluates.done {p : Skeleton} (h : p.active = false) : p.Evaluates p :=
  .intro 0 (.intro rfl h)

theorem evaluates_sweep_iff (p r : Skeleton) : p.sweep.Evaluates r <-> p.Evaluates r := by
  constructor
  . intro e
    let .intro n h := e
    exact .intro (n+1) (.intro ((run_succ p n).trans h.1) h.2)
  . intro e
    let .intro n h := e
    cases n with
    | zero =>
      have same : p = r := h.1
      subst r
      rw [sweep_inactive h.2]
      exact Evaluates.done h.2
    | succ n => exact .intro n (.intro ((run_succ p n).symm.trans h.1) h.2)

/-- Binary rule constructors run both premises once per sweep. A common
    stopping time exists even if the premises take different numbers of steps. -/
structure SweepPair (f : Skeleton -> Skeleton -> Skeleton) : Prop where
  active : forall p q, (f p q).active = (p.active || q.active)
  sweep : forall p q, (f p q).sweep = f p.sweep q.sweep

theorem SweepPair.run {f} (op : SweepPair f) (p q : Skeleton) (n : Nat) :
    (f p q).run n = f (p.run n) (q.run n) := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih => rw [run_succ, op.sweep, run_succ p, run_succ q, ih]

theorem SweepPair.eval {f} (op : SweepPair f) {p q x y : Skeleton}
    (ep : p.Evaluates x) (eq : q.Evaluates y) : (f p q).Evaluates (f x y) := by
  let .intro n hn := ep
  let .intro m hm := eq
  refine .intro (n+m) (.intro ?_ ((op.active x y).trans (Bool.or_eq_false_iff.mpr (.intro hn.2 hm.2))))
  rw [op.run, run_stable hn.1 hn.2, Nat.add_comm, run_stable hm.1 hm.2]

theorem SweepPair.invert {f} (op : SweepPair f) {p q z : Skeleton} (e : (f p q).Evaluates z) :
    Exists fun x => Exists fun y => p.Evaluates x /\ q.Evaluates y /\ z = f x y := by
  let .intro n (.intro same free) := e
  rw [op.run] at same
  rw [<- same, op.active] at free
  let .intro l r := Bool.or_eq_false_iff.mp free
  exact .intro _ (.intro _ (.intro (.intro n (.intro rfl l)) (.intro (.intro n (.intro rfl r)) same.symm)))

private theorem run_exchange (route : Route) (p : Skeleton) (n : Nat) :
    (exchange route p).run n = exchange route (p.run n) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [run_succ, run_succ p, sweep, ih]

theorem Evaluates.exchange {p x : Skeleton} (e : p.Evaluates x) (r : Route) :
    (exchange r p).Evaluates (exchange r x) := by
  let .intro n h := e
  exact .intro n (.intro (by rw [run_exchange, h.1]) h.2)

theorem Evaluates.tensor {p q x y : Skeleton} (ep : p.Evaluates x) (eq : q.Evaluates y) :
    (tensorR p q).Evaluates (tensorR x y) :=
  (SweepPair.eval (f := tensorR) (.mk (fun _ _ => rfl) (fun _ _ => rfl)) ep eq)

/-- The root interaction after both premises have finished. -/
def interact (p q : Skeleton) := match p with
  | .id => q
  | _ => p.consume q 0

theorem cut_sweep_free {p q : Skeleton} (fp : p.active = false) (fq : q.active = false) :
    (cut p q).sweep = interact p q := by
  simp only [sweep, fp, fq, Bool.false_eq_true, ite_false, interact]
  cases p <;> rfl

private theorem eval_cut_left (p q r : Skeleton) (n : Nat) :
    (cut (p.run n) q).Evaluates r <-> (cut p q).Evaluates r := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, ih]
    cases hp : p.active with
    | false => rw [sweep_inactive hp]
    | true => simpa only [sweep, hp, ite_true] using evaluates_sweep_iff (cut p q) r

private theorem eval_cut_right {p : Skeleton} (fp : p.active = false) (q r : Skeleton) (n : Nat) :
    (cut p (q.run n)).Evaluates r <-> (cut p q).Evaluates r := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, ih]
    cases hq : q.active with
    | false => rw [sweep_inactive hq]
    | true => simpa only [sweep, fp, hq, Bool.false_eq_true, ite_false, ite_true] using
        evaluates_sweep_iff (cut p q) r

theorem evaluates_cut_iff {p q x y : Skeleton} (ep : p.Evaluates x) (eq : q.Evaluates y)
    (out : Skeleton) : (cut p q).Evaluates out <-> (interact x y).Evaluates out := by
  let .intro n hn := ep
  let .intro m hm := eq
  rw [<- eval_cut_left p q out n, hn.1, <- eval_cut_right hn.2 q out m, hm.1,
    <- evaluates_sweep_iff, cut_sweep_free hn.2 hm.2]

/-- Invert a finished cut. The strategy finishes each premise before it
    interacts, so both premise results are determined by the same run. -/
theorem Evaluates.cut_inputs {p q z : Skeleton} (e : (cut p q).Evaluates z) :
    Exists fun x => Exists fun y => p.Evaluates x /\ q.Evaluates y := by
  let .intro n hn := e
  have done : ((cut p q).run n).active = false := by rw [hn.1, hn.2]
  clear e hn
  induction n generalizing p q with
  | zero => cases done
  | succ n ih =>
    rw [run_succ] at done
    cases lp : p.active with
    | true =>
      simp only [sweep, lp, ite_true] at done
      let .intro x (.intro y pair) := ih done
      exact .intro x (.intro y (.intro ((evaluates_sweep_iff p x).mp pair.1) pair.2))
    | false =>
      cases rq : q.active with
      | true =>
        simp only [sweep, lp, rq, Bool.false_eq_true, ite_false, ite_true] at done
        let .intro x (.intro y pair) := ih done
        exact .intro x (.intro y (.intro pair.1 ((evaluates_sweep_iff q y).mp pair.2)))
      | false => exact .intro p (.intro q (.intro (.done lp) (.done rq)))

theorem Evaluates.exchange_inv {p z : Skeleton} {r : Route} (e : (Skeleton.exchange r p).Evaluates z) :
    Exists fun x => p.Evaluates x /\ z = Skeleton.exchange r x := by
  let .intro n hn := e
  let .intro same free := hn
  rw [run_exchange] at same
  exact .intro _ (.intro (.intro n (.intro rfl ((show (Skeleton.exchange r (p.run n)).active = false from by rw [same, free])))) same.symm)

theorem Evaluates.tensor_inv {p q z : Skeleton} (e : (tensorR p q).Evaluates z) :
    Exists fun x => Exists fun y => p.Evaluates x /\ q.Evaluates y /\ z = tensorR x y :=
  SweepPair.invert (f := tensorR) (.mk (fun _ _ => rfl) (fun _ _ => rfl)) e

/-- Evaluating an input ahead of time preserves every final result. -/
def SameResults (p q : Skeleton) : Prop := forall z, p.Evaluates z <-> q.Evaluates z

theorem Evaluates.sameResults {p x : Skeleton} (e : p.Evaluates x) : SameResults p x := by
  intro z
  constructor
  . intro ez
    rw [e.unique ez]
    exact .done ez.free
  . intro ez
    rwa [<- (Evaluates.done e.free).unique ez]

private theorem cut_of_results {p q p' q' z : Skeleton} (e : (cut p q).Evaluates z)
    (left : forall x, p.Evaluates x -> p'.Evaluates x)
    (right : forall y, q.Evaluates y -> q'.Evaluates y) : (cut p' q').Evaluates z := by
  let .intro x (.intro y inputs) := e.cut_inputs
  exact (evaluates_cut_iff (left x inputs.1) (right y inputs.2) z).mpr
    ((evaluates_cut_iff inputs.1 inputs.2 z).mp e)

theorem SameResults.cut {p p' q q' : Skeleton} (l : SameResults p p') (r : SameResults q q') :
    SameResults (.cut p q) (.cut p' q') := fun _ =>
  .intro (fun e => cut_of_results e (fun x => (l x).mp) (fun x => (r x).mp))
    (fun e => cut_of_results e (fun x => (l x).mpr) (fun x => (r x).mpr))

/-- A structural wrapper that runs its child once per sweep has the same
    stopping times as its child. Its final result retains the wrapper. -/
structure SweepWrapper (f : Skeleton -> Skeleton) : Prop where
  active : forall p, (f p).active = p.active
  sweep : forall p, (f p).sweep = f p.sweep

theorem SweepWrapper.run {f} (op : SweepWrapper f) (p : Skeleton) (n : Nat) :
    (f p).run n = f (p.run n) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [run_succ, op.sweep, run_succ p, ih]

theorem SweepWrapper.eval {f} (op : SweepWrapper f) {p x : Skeleton} (e : p.Evaluates x) :
    (f p).Evaluates (f x) := by
  let .intro n hn := e
  exact .intro n (.intro (by rw [op.run, hn.1]) ((op.active x).trans hn.2))

theorem SweepWrapper.invert {f} (op : SweepWrapper f) {p z : Skeleton} (e : (f p).Evaluates z) :
    Exists fun x => p.Evaluates x /\ z = f x := by
  let .intro n hn := e
  let .intro same free := hn
  rw [op.run] at same
  have child : (p.run n).active = false := by rw [<- op.active, same, free]
  exact .intro _ (.intro (.intro n (.intro rfl child)) same.symm)

theorem SweepWrapper.congr {f} (op : SweepWrapper f) {p q : Skeleton} (eq : SameResults p q) :
    SameResults (f p) (f q) := by
  intro z
  constructor
  . intro e
    let .intro x hx := op.invert e
    rw [hx.2]
    exact op.eval ((eq x).mp hx.1)
  . intro e
    let .intro x hx := op.invert e
    rw [hx.2]
    exact op.eval ((eq x).mpr hx.1)

end Skeleton

theorem Tree.evaluates_of_terminates {P G} {h : History S N P G} {g a}
    (p : Tree .full h g a) (hp : p.check = true) (finite : Terminates p) :
    Exists fun out => p.shape.Evaluates out /\ out.width = g.length := by
  let .intro n done := finite
  refine .intro (p.reduce n).val.shape (.intro ?_ (Tree.shape_width _))
  exact .intro n (.intro (p.shape_reduce n hp).symm ((p.reduce n).val.shape_active.trans done))

theorem Tree.terminates_of_evaluates {P G} {h : History S N P G} {g a}
    (p : Tree .full h g a) (hp : p.check = true) {out : Skeleton} (e : p.shape.Evaluates out) :
    Terminates p := by
  let .intro n hn := e
  exact .intro n (by rw [<- Tree.shape_active, p.shape_reduce n hp, hn.1, hn.2])

theorem Tree.evaluated_width {P G} {h : History S N P G} {g a}
    (p : Tree .full h g a) (hp : p.check = true) {out : Skeleton} (e : p.shape.Evaluates out) :
    out.width = g.length := by
  let .intro n hn := e
  rw [<- hn.1, <- p.shape_reduce n hp, Tree.shape_width]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
