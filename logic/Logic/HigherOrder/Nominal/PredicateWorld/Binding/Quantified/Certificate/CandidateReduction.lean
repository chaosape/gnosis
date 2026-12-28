import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Actual evaluation preserves and reflects termination, including its
    stopped state. -/
theorem sweepTerminates_iff {g a} (p : Tree .full h g a) :
    Terminates p.sweep.val <-> Terminates p := by
  cases active : p.hasCut with
  | false => rw [p.sweepCutFree active]
  | true => exact nextTerminates_iff (.intro active rfl)

theorem CheckedTerminating.sweep {g a} {p : Tree .full h g a} (checkedRun : CheckedTerminating p) : CheckedTerminating p.sweep.val :=
  .intro (p.sweepAccepted checkedRun.1) ((sweepTerminates_iff p).mpr checkedRun.2)

/-- Every arbitrary saturated candidate is stable under actual evaluation.
    This is derived from its tests, not imposed as a candidate axiom. -/
theorem Saturated.sweepMember {g a} (x : Saturated h a) (p : Tree .full h g a)
    (member : x.predicate p) : x.predicate p.sweep.val := by
  apply x.closed
  refine .intro (p.sweepAccepted (x.membersTerminate p member).1) ?_
  intro d c q test
  exact (cutLeftTerminates_iff p q).mpr (test.2 p member)

/-- Backwards expansion requires acceptance of the original tree. -/
theorem Saturated.expandMember {g a} (x : Saturated h a) (p : Tree .full h g a)
    (accepted : p.check = true) (member : x.predicate p.sweep.val) : x.predicate p := by
  apply x.closed
  refine .intro accepted ?_
  intro d c q test
  exact (cutLeftTerminates_iff p q).mp (test.2 p.sweep.val member)

theorem Saturated.sweepMember_iff {g a} (x : Saturated h a) (p : Tree .full h g a)
    (accepted : p.check = true) : x.predicate p.sweep.val <-> x.predicate p :=
  .intro (x.expandMember p accepted) (x.sweepMember p)

/-- Consumer tests are also stable under actual reduction, using the
    producer-termination condition already established by the candidate. -/
theorem Tests.sweep {a d c} {x : Predicate h a} (checkedRun : AllTerminate x)
    {q : Tree .full h (a :: d) c} (test : Tests x q) : Tests x q.sweep.val := by
  refine .intro test.1.sweep ?_
  intro g p member
  exact (cutRightTerminates_iff p q (checkedRun p member).2).mpr (test.2 p member)

theorem Tests.expand {a d c} {x : Predicate h a} (checkedRun : AllTerminate x)
    {q : Tree .full h (a :: d) c} (accepted : q.check = true)
    (test : Tests x q.sweep.val) : Tests x q := by
  refine .intro (.intro accepted ((sweepTerminates_iff q).mp test.1.2)) ?_
  intro g p member
  exact (cutRightTerminates_iff p q (checkedRun p member).2).mp (test.2 p member)

theorem Saturated.reduceMember_iff {g a} (x : Saturated h a) (p : Tree .full h g a)
    (fuel : Nat) (accepted : p.check = true) :
    x.predicate (p.reduce fuel).val <-> x.predicate p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [p.reduceSuccessor fuel, ih p.sweep.val (p.sweepAccepted accepted)]
    exact x.sweepMember_iff p accepted

/-- It suffices to test a saturated candidate on the actual cut-free output
    of each input member. This is an equivalence, not global membership. -/
theorem Saturated.member_iff_output {g a} (x : Saturated h a) (p : Tree .full h g a)
    (accepted : p.check = true) : x.predicate p <->
      Exists fun fuel => (p.reduce fuel).val.hasCut = false /\ x.predicate (p.reduce fuel).val := by
  constructor
  . intro member
    let .intro fuel done := (x.membersTerminate p member).2
    exact .intro fuel (.intro done ((x.reduceMember_iff p fuel accepted).mpr member))
  . intro output
    let .intro fuel found := output
    exact (x.reduceMember_iff p fuel accepted).mp found.2

/-- Candidate membership respects evaluation of a cut's producer before the
    principal interaction, even when this cut is itself tested by another cut. -/
theorem Saturated.cutLeftMember_iff {g d a c} (x : Saturated h c)
    (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (accepted : (Tree.cut p q).check = true) :
    x.predicate (.cut p.sweep.val q) <-> x.predicate (.cut p q) := by
  cases active : p.hasCut with
  | false => rw [p.sweepCutFree active]
  | true =>
    rw [(p.cutLeftStep q active).2]
    exact x.sweepMember_iff (.cut p q) accepted

theorem Saturated.cutRightMember_iff {g d a c} (x : Saturated h c)
    (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (accepted : (Tree.cut p q).check = true) (finite : Terminates p) :
    x.predicate (.cut p q.sweep.val) <-> x.predicate (.cut p q) := by
  have acc := terminatesAccessible p finite
  clear finite
  induction acc with
  | intro p next ih =>
    cases left : p.hasCut with
    | false =>
      cases right : q.hasCut with
      | false => rw [q.sweepCutFree right]
      | true =>
        rw [(p.cutRightStep q left right).2]
        exact x.sweepMember_iff (.cut p q) accepted
    | true =>
      have pair : p.check = true /\ q.check = true := by
        simpa only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true] using accepted
      have swept : (Tree.cut p q.sweep.val).check = true := by
        simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
        exact .intro pair.1 (q.sweepAccepted pair.2)
      rw [<- x.cutLeftMember_iff p q.sweep.val swept, <- x.cutLeftMember_iff p q accepted]
      exact ih p.sweep.val (.intro left rfl) ((p.cutLeftStep q left).accepted accepted)

theorem Saturated.cutReduceRightMember_iff {g d a c} (x : Saturated h c)
    (p : Tree .full h g a) (q : Tree .full h (a :: d) c) (fuel : Nat)
    (accepted : (Tree.cut p q).check = true) (finite : Terminates p) :
    x.predicate (.cut p (q.reduce fuel).val) <-> x.predicate (.cut p q) := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    have pair : p.check = true /\ q.check = true := by
      simpa only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true] using accepted
    have swept : (Tree.cut p q.sweep.val).check = true := by
      simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
      exact .intro pair.1 (q.sweepAccepted pair.2)
    rw [q.reduceSuccessor fuel, ih q.sweep.val swept]
    exact x.cutRightMember_iff p q accepted finite

theorem Tests.reduce {a d c} {x : Predicate h a} (checkedRun : AllTerminate x)
    {q : Tree .full h (a :: d) c} (test : Tests x q) (fuel : Nat) :
    Tests x (q.reduce fuel).val := by
  induction fuel generalizing q with
  | zero => exact test
  | succ fuel ih =>
    rw [q.reduceSuccessor fuel]
    exact ih (test.sweep checkedRun)

theorem Saturated.contextCastMember_iff {g d a} (x : Saturated h a)
    (eq : g = d) (p : Tree .full h g a) :
    x.predicate (Eq.ndrec (motive := fun ctx => Tree .full h ctx a) p eq) <-> x.predicate p := by
  cases eq
  rfl

/-- Identity application preserves membership in every arbitrary candidate,
    including candidates smaller than the maximal terminating one. -/
theorem Saturated.rightIdentityMember {g a} (x : Saturated h a) (p : Tree .full h g a)
    (member : x.predicate p) : x.predicate (.cut p .id) := by
  have acc := x.reflects p member
  induction acc with
  | intro p next ih =>
    have accepted : (Tree.cut p .id).check = true := by
      simpa only [Tree.check, fullMode, Bool.true_and, Bool.and_true] using (x.membersTerminate p member).1
    cases active : p.hasCut with
    | true =>
      apply (x.cutLeftMember_iff p .id accepted).mp
      exact ih p.sweep.val (.intro active rfl) (x.sweepMember p member)
    | false =>
      apply x.expandMember (.cut p .id) accepted
      rw [p.sweepCutRightIdentity active]
      exact (x.contextCastMember_iff (List.append_nil _).symm p).mpr member

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates
