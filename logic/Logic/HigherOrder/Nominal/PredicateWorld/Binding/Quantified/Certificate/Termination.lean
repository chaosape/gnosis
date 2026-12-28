import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Reduction

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- The actual deterministic runner takes a sweep only while cuts remain.
    The relation is oriented for accessibility: successor first, source second.
    It includes no assumption of progress, acceptance or termination. -/
def Next {P G} {h : History S N P G} {g c} (q p : Tree .full h g c) : Prop :=
  p.hasCut = true /\ q = p.sweep.val

/-- Finite success of the actual executable passes, not existence of an
    unrelated cut-free derivation. -/
def Terminates {P G} {h : History S N P G} {g c} (p : Tree .full h g c) : Prop :=
  Exists fun fuel => (p.reduce fuel).val.hasCut = false

theorem Next.accepted {P G} {h : History S N P G} {g c} {p q : Tree .full h g c}
    (step : Next q p) (accepted : p.check = true) : q.check = true := by
  rw [step.2]
  exact p.sweepAccepted accepted

theorem Next.deterministic {P G} {h : History S N P G} {g c} {p q r : Tree .full h g c}
    (left : Next q p) (right : Next r p) : q = r := left.2.trans right.2.symm

theorem next_iff {P G} {h : History S N P G} {g c} (p : Tree .full h g c) :
    (Exists fun q => Next q p) <-> p.hasCut = true := by
  constructor
  . exact fun ex => ex.elim (fun _ step => step.1)
  . exact fun active => .intro p.sweep.val (.intro active rfl)

theorem cutFreeAccessible {P G} {h : History S N P G} {g c} (p : Tree .full h g c)
    (no : p.hasCut = false) : Acc Next p := by
  apply Acc.intro p
  intro q step
  have impossible := step.1
  rw [no] at impossible
  cases impossible

/-- Accessibility of this specific strategy supplies a finite fuel witness.
    The converse below shows that this is the exact required obligation. -/
theorem accessibleTerminates {P G} {h : History S N P G} {g c} (p : Tree .full h g c)
    (accessible : Acc Next p) : Terminates p := by
  induction accessible with
  | intro p _ ih =>
    cases no : p.hasCut with
    | false => exact .intro 0 no
    | true =>
      let .intro fuel done := ih p.sweep.val (.intro no rfl)
      refine .intro (fuel + 1) ?_
      have active : Not (p.hasCut = false) := by rw [no]; exact Bool.noConfusion
      simpa only [Tree.reduce, ite_eq_right active] using done

theorem terminatesAccessible {P G} {h : History S N P G} {g c} (p : Tree .full h g c)
    (finite : Terminates p) : Acc Next p := by
  cases finite
  rename_i fuel done
  induction fuel generalizing p with
  | zero => exact cutFreeAccessible p done
  | succ fuel ih =>
    cases no : p.hasCut with
    | false => exact cutFreeAccessible p no
    | true =>
      have active : Not (p.hasCut = false) := by rw [no]; exact Bool.noConfusion
      have child : (p.sweep.val.reduce fuel).val.hasCut = false := by
        simpa only [Tree.reduce, ite_eq_right active] using done
      apply Acc.intro p
      intro q step
      rw [step.2]
      exact ih _ child

theorem terminates_iff_accessible {P G} {h : History S N P G} {g c} (p : Tree .full h g c) :
    Terminates p <-> Acc Next p := .intro (terminatesAccessible p) (accessibleTerminates p)

theorem terminatesOfCutFree {P G} {h : History S N P G} {g c} (p : Tree .full h g c)
    (no : p.hasCut = false) : Terminates p := .intro 0 no

/-- For an active input, termination is equivalent to termination after its
    actual next sweep. No claim that the sweep decreases syntax size is made. -/
theorem nextTerminates_iff {P G} {h : History S N P G} {g c} {p q : Tree .full h g c}
    (step : Next q p) : Terminates q <-> Terminates p := by
  constructor
  . intro finite
    let .intro fuel done := finite
    refine .intro (fuel + 1) ?_
    have active : Not (p.hasCut = false) := by rw [step.1]; exact Bool.noConfusion
    rw [Tree.reduce, ite_eq_right active]
    change (p.sweep.val.reduce fuel).val.hasCut = false
    rw [<- step.2]
    exact done
  . intro finite
    exact accessibleTerminates q ((terminatesAccessible p finite).inv step)

/-- An active self-loop cannot terminate. This statement is about the runner,
    rather than an impossibility of proving the input sequent. -/
theorem selfLoopNotTerminates {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (active : p.hasCut = true) (loop : p.sweep.val = p) :
    Not (Terminates p) := by
  intro finite
  have accessible := terminatesAccessible p finite
  have noSelf : forall q : Tree .full h g c, Acc Next q -> Not (Next q q) := by
    intro q acc
    induction acc with
    | intro q next ih => exact fun step => ih q step step
  exact noSelf p accessible (.intro active loop.symm)

/-- The acceptance restriction belongs in the global termination goal.
    Rejected trees are allowed to retain explicit unsupported cuts forever. -/
abbrev AcceptedTree {P G} (h : History S N P G) (g : Context S N P G) (c : Formula S N P G) :=
  {p : Tree .full h g c // p.check = true}

def AcceptedNext {P G} {h : History S N P G} {g c} (q p : AcceptedTree h g c) : Prop :=
  Next q.val p.val

theorem acceptedAccessible_iff {P G} {h : History S N P G} {g c} (p : AcceptedTree h g c) :
    Acc AcceptedNext p <-> Acc Next p.val := by
  constructor
  . intro acc
    induction acc with
    | intro p next ih =>
      apply Acc.intro p.val
      intro q step
      exact ih (.mk q (step.accepted p.property)) step
  . intro acc
    generalize ep : p.val = tree at acc
    induction acc generalizing p with
    | intro tree next ih =>
      apply Acc.intro p
      intro q step
      apply ih q.val ?_ q rfl
      change Next q.val p.val at step
      rwa [ep] at step

/-- This equivalence states the remaining global theorem exactly. Neither
    direction supplies it merely from acceptance or object cut elimination. -/
theorem allAcceptedTerminate_iff_wellFounded {P G} (h : History S N P G)
    (g : Context S N P G) (c : Formula S N P G) :
    (forall p : Tree .full h g c, p.check = true -> Terminates p) <->
      WellFounded (AcceptedNext (h := h) (g := g) (c := c)) := by
  constructor
  . intro all
    apply WellFounded.intro
    intro p
    exact (acceptedAccessible_iff p).mpr (terminatesAccessible p.val (all p.val p.property))
  . intro wf p accepted
    exact accessibleTerminates p ((acceptedAccessible_iff (.mk p accepted)).mp (wf.apply (.mk p accepted)))

/-- The public bounded API succeeds exactly when the original input is
    accepted and the actual bounded run has removed every cut. -/
theorem eliminateCutsWithinSome_iff {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (fuel : Nat) :
    (Exists fun q => p.eliminateCutsWithin fuel = some q) <->
      p.check = true /\ (p.reduce fuel).val.hasCut = false := by
  by_cases accepted : p.check = true
  . by_cases done : (p.reduce fuel).val.hasCut = false
    . simp only [Tree.eliminateCutsWithin, dite_eq_left accepted, dite_eq_left done]
      exact .intro (fun _ => .intro accepted done) (fun _ => .intro _ rfl)
    . simp only [Tree.eliminateCutsWithin, dite_eq_left accepted, dite_eq_right done]
      constructor
      . intro ex
        let .intro q eq := ex
        cases eq
      . exact fun pair => False.elim (done pair.2)
  . simp only [Tree.eliminateCutsWithin, dite_eq_right accepted]
    constructor
    . intro ex
      let .intro q eq := ex
      cases eq
    . exact fun pair => False.elim (accepted pair.1)

theorem terminates_iff_success {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (accepted : p.check = true) :
    Terminates p <-> Exists fun fuel => Exists fun q => p.eliminateCutsWithin fuel = some q := by
  constructor
  . intro finite
    let .intro fuel done := finite
    exact .intro fuel ((eliminateCutsWithinSome_iff p fuel).mpr (.intro accepted done))
  . intro success
    let .intro fuel found := success
    exact .intro fuel ((eliminateCutsWithinSome_iff p fuel).mp found).2

theorem eliminateCutsWithinStable {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (fuel more : Nat)
    (success : Exists fun q => p.eliminateCutsWithin fuel = some q) :
    p.eliminateCutsWithin (fuel + more) = p.eliminateCutsWithin fuel := by
  have checked := (eliminateCutsWithinSome_iff p fuel).mp success
  have stable := p.reduceStable fuel more checked.2
  simp only [Tree.eliminateCutsWithin, dite_eq_left checked.1, stable]

/-- A bounded failure at every fuel is an exact obstruction for this
    strategy. It does not refute the existence of other cut-free proofs. -/
theorem notTerminates_iff {P G} {h : History S N P G} {g c} (p : Tree .full h g c) :
    Not (Terminates p) <-> forall fuel, (p.reduce fuel).val.hasCut = true := by
  constructor
  . intro never fuel
    cases no : (p.reduce fuel).val.hasCut with
    | true => rfl
    | false => exact False.elim (never (.intro fuel no))
  . intro always finite
    let .intro fuel done := finite
    rw [always fuel] at done
    cases done

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
