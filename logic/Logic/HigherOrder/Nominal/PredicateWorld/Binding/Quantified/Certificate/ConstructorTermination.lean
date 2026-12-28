import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Unary contexts that literally commute with a sweep and preserve the cut
    guard. These laws are proved below for all unary rules, including rewrite
    with the local producer-rewriting strategy. Arbitrary world transport is
    not assumed to satisfy these equations. -/
structure UnarySweep {P Q G H} (h : History S N P G) (k : History S N Q H)
    (g : Context S N P G) (d : Context S N Q H) (a : Formula S N P G) (c : Formula S N Q H) where
  apply : Tree .full h g a -> Tree .full k d c
  hasCut : forall p, (apply p).hasCut = p.hasCut
  sweep : forall p, (apply p).sweep.val = apply p.sweep.val

theorem UnarySweep.reduce {P Q G H} {h : History S N P G} {k : History S N Q H} {g d a c}
    (u : UnarySweep h k g d a c) (p : Tree .full h g a) (fuel : Nat) :
    ((u.apply p).reduce fuel).val = u.apply (p.reduce fuel).val := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [Tree.reduceSuccessor, u.sweep, ih, p.reduceSuccessor]

theorem UnarySweep.accessible {P Q G H} {h : History S N P G} {k : History S N Q H} {g d a c}
    (u : UnarySweep h k g d a c) (p : Tree .full h g a) (acc : Acc Next p) : Acc Next (u.apply p) := by
  induction acc with
  | intro p children ih =>
    apply Acc.intro
    intro q step
    rw [step.2, u.sweep]
    apply ih p.sweep.val
    exact .intro ((u.hasCut p).symm.trans step.1) rfl

theorem UnarySweep.terminates {P Q G H} {h : History S N P G} {k : History S N Q H} {g d a c}
    (u : UnarySweep h k g d a c) (p : Tree .full h g a) (finite : Terminates p) : Terminates (u.apply p) :=
  accessibleTerminates _ (u.accessible p (terminatesAccessible p finite))

/-- A unary rule preserves and reflects finite success of the actual runner.
    The reverse direction runs the same number of sweeps and uses the saved
    cut guard after the wrapper has removed its surrounding rule. -/
theorem UnarySweep.terminates_iff {P Q G H} {h : History S N P G} {k : History S N Q H}
    {g d a c} (u : UnarySweep h k g d a c) (p : Tree .full h g a) :
    Terminates (u.apply p) <-> Terminates p := by
  constructor
  . intro finite
    let .intro fuel done := finite
    refine .intro fuel ?_
    rw [<- u.hasCut, <- u.reduce]
    exact done
  . exact u.terminates p

/-- The constructor conclusion enters the maximal terminating candidate.
    Only the constructor's checker side conditions remain as hypotheses;
    no termination hypothesis for the conclusion is assumed. -/
theorem UnarySweep.checkedRun {P Q G H} {h : History S N P G} {k : History S N Q H} {g d a c}
    (u : UnarySweep h k g d a c) (p : Tree .full h g a) (finite : Terminates p)
    (accepted : (u.apply p).check = true) : Candidates.CheckedTerminating (u.apply p) :=
  .intro accepted (u.terminates p finite)

/-- Membership of a premise in any candidate gives membership of the unary
    conclusion in the maximal candidate, with its checker conditions explicit.
    This does not identify that maximal candidate with a connective's still-open
    world-indexed reducibility interpretation. -/
theorem UnarySweep.member {P Q G H} {h : History S N P G} {k : History S N Q H} {g d a c}
    (u : UnarySweep h k g d a c) (x : Candidates.Saturated h a) (p : Tree .full h g a)
    (member : x.predicate p) (accepted : (u.apply p).check = true) :
    (Candidates.terminatingCandidate k c).predicate (u.apply p) :=
  u.checkedRun p (x.membersTerminate p member).2 accepted

namespace UnarySweep
variable {P G} {h : History S N P G}

def oneL {g a} : UnarySweep h h g (.fixed .one :: g) a a := .mk Tree.oneL (fun _ => rfl) (fun _ => rfl)
def tensorL {g a b c} : UnarySweep h h (a :: b :: g) (.tensor a b :: g) c c :=
  .mk Tree.tensorL (fun _ => rfl) (fun _ => rfl)
def lolliR {g a b} : UnarySweep h h (a :: g) g b (.lolli a b) :=
  .mk Tree.lolliR (fun _ => rfl) (fun _ => rfl)
def withL1 {g a b c} : UnarySweep h h (a :: g) (.conj a b :: g) c c :=
  .mk Tree.withL1 (fun _ => rfl) (fun _ => rfl)
def withL2 {g a b c} : UnarySweep h h (b :: g) (.conj a b :: g) c c :=
  .mk Tree.withL2 (fun _ => rfl) (fun _ => rfl)
def plusR1 {g a b} : UnarySweep h h g g a (.plus a b) :=
  .mk Tree.plusR1 (fun _ => rfl) (fun _ => rfl)
def plusR2 {g a b} : UnarySweep h h g g b (.plus a b) :=
  .mk Tree.plusR2 (fun _ => rfl) (fun _ => rfl)
def promote {g a} : UnarySweep h h g g a (.bang a) :=
  .mk Tree.promote (fun _ => rfl) (fun _ => rfl)
def derelict {g a c} : UnarySweep h h (a :: g) (.bang a :: g) c c :=
  .mk Tree.derelict (fun _ => rfl) (fun _ => rfl)
def weaken {g a c} : UnarySweep h h g (.bang a :: g) c c :=
  .mk Tree.weaken (fun _ => rfl) (fun _ => rfl)
def contract {g a c} : UnarySweep h h (.bang a :: .bang a :: g) (.bang a :: g) c c :=
  .mk Tree.contract (fun _ => rfl) (fun _ => rfl)
def exchange {g d a} (e : Permutation g d) : UnarySweep h h g d a a :=
  .mk (.exchange e) (fun _ => rfl) (fun _ => rfl)
def factL {g c} (f : Equational.Fact S N G) : UnarySweep h h g (.fact f :: g) c c :=
  .mk (.factL f) (fun _ => rfl) (fun _ => rfl)
def contractFact {g c} (f : Equational.Fact S N G) :
    UnarySweep h h (.fact f :: .fact f :: g) (.fact f :: g) c c :=
  .mk (.contractFact f) (fun _ => rfl) (fun _ => rfl)
def factR {g f} (e : FactTree h.terms [] f) : UnarySweep h h g g (.fixed .one) (.fact f) :=
  .mk (.factR e) (fun _ => rfl) (fun _ => rfl)
def allR {g s a} : UnarySweep (.ordinary s h) h (weakenTerm s g) g a (.all s a) :=
  .mk Tree.allR (fun _ => rfl) (fun _ => rfl)
def allL {g s a c} (t : Term S G s) : UnarySweep h h (a.instantiateTerm t :: g) (.all s a :: g) c c :=
  .mk (.allL t) (fun _ => rfl) (fun _ => rfl)
def exR {g s a} (t : Term S G s) : UnarySweep h h g g (a.instantiateTerm t) (.ex s a) :=
  .mk (.exR t) (fun _ => rfl) (fun _ => rfl)
def exL {g s a c} : UnarySweep (.ordinary s h) h (a :: weakenTerm s g) (.ex s a :: g)
    (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)) c :=
  .mk Tree.exL (fun _ => rfl) (fun _ => rfl)
def allPredR {g K a} : UnarySweep (.predicate K h) h (weakenPredicate K g) g a (.allPred K a) :=
  .mk Tree.allPredR (fun _ => rfl) (fun _ => rfl)
def allPredL {g K a c} (v : Formula S N P (K ++ G)) :
    UnarySweep h h (a.instantiatePredicate v :: g) (.allPred K a :: g) c c :=
  .mk (.allPredL v) (fun _ => rfl) (fun _ => rfl)
def exPredR {g K a} (v : Formula S N P (K ++ G)) : UnarySweep h h g g (a.instantiatePredicate v) (.exPred K a) :=
  .mk (.exPredR v) (fun _ => rfl) (fun _ => rfl)
def exPredL {g K a c} : UnarySweep (.predicate K h) h (a :: weakenPredicate K g) (.exPred K a :: g)
    (c.rename (fun i => .there i)) c :=
  .mk Tree.exPredL (fun _ => rfl) (fun _ => rfl)
def blockR {g s bodies a} (allowed : List.Mem s N) : UnarySweep (.fresh s allowed h) h
    (bodies ++ weakenTerm s g) (bodies.map (.nabla s allowed) ++ g) a (.nabla s allowed a) :=
  .mk Tree.blockR (fun _ => rfl) (fun _ => rfl)
def blockL {g s bodies c} (allowed : List.Mem s N) : UnarySweep (.fresh s allowed h) h
    (bodies ++ weakenTerm s g) (bodies.map (.nabla s allowed) ++ g)
    (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)) c :=
  .mk Tree.blockL (fun _ => rfl) (fun _ => rfl)

def rewrite {fs g a b} (e : InstanceTree h fs a b) : UnarySweep h h g (fs.map Formula.fact ++ g) a b :=
  .mk (.rewrite e) (fun _ => rfl) (fun _ => rfl)

end UnarySweep
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
