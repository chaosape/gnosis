import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.IdentityTermination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- A proof-specific predicate retains the whole input certificate and its
    exact linear context. This layer fixes a mixed history and formula;
    naturality under world maps is a further obligation. -/
abbrev Predicate (h : History S N P G) (a : Formula S N P G) :=
  {g : Context S N P G} -> Tree .full h g a -> Prop

def Included {a} (x y : Predicate h a) : Prop := forall {g} (p : Tree .full h g a), x p -> y p

/-- The pole is finite success of the actual runner. Acceptance is explicit;
    no existence theorem for object derivations is used. -/
def CheckedTerminating {g a} (p : Tree .full h g a) : Prop := p.check = true /\ Terminates p

def AllTerminate {a} (x : Predicate h a) : Prop := forall {g} (p : Tree .full h g a), x p -> CheckedTerminating p

/-- Tests are terminating consumer certificates, with arbitrary result
    formulas and side resources. Requiring termination of each test keeps
    identity neutral even for an empty seed; it assumes no global theorem.
    Orthogonality runs the explicit cut on the input. -/
def Tests {a d c} (x : Predicate h a) (q : Tree .full h (a :: d) c) : Prop :=
  CheckedTerminating q /\ forall {g} (p : Tree .full h g a), x p -> Terminates (.cut p q)

def close {a} (x : Predicate h a) : Predicate h a := fun p =>
  p.check = true /\ forall {d c} (q : Tree .full h (a :: d) c), Tests x q -> Terminates (.cut p q)

def Closed {a} (x : Predicate h a) : Prop := Included (close x) x

theorem enter {a} {x : Predicate h a} (checkedRun : AllTerminate x) : Included x (close x) := by
  intro g p member
  exact .intro (checkedRun p member).1 (fun q test => test.2 p member)

theorem testsAntitone {a d c} {x y : Predicate h a} (below : Included x y)
    {q : Tree .full h (a :: d) c} (test : Tests y q) : Tests x q :=
  .intro test.1 (fun p member => test.2 p (below p member))

theorem closeMono {a} {x y : Predicate h a} (below : Included x y) : Included (close x) (close y) := by
  intro g p member
  exact .intro member.1 (fun q test => member.2 q (testsAntitone below test))

/-- The identity test is admissible for every terminating seed, including
    seeds not obtained by interpreting any formula. -/
theorem identityTest {a} {x : Predicate h a} (checkedRun : AllTerminate x) :
    Tests x (Tree.id (m := .full) (g := h) (A := a)) := by
  refine .intro (.intro rfl (terminatesOfCutFree .id rfl)) ?_
  intro g p member
  exact (terminatesCutRightIdentity_iff p).mpr (checkedRun p member).2

/-- Saturation preserves actual termination. The proof tests the same input
    against identity and uses the checked strategy equation to reflect it. -/
theorem closeTerminates {a} {x : Predicate h a} (checkedRun : AllTerminate x) : AllTerminate (close x) := by
  intro g p member
  exact .intro member.1 ((terminatesCutRightIdentity_iff p).mp (member.2 .id (identityTest checkedRun)))

theorem testsClose_iff {a d c} {x : Predicate h a} (checkedRun : AllTerminate x)
    (q : Tree .full h (a :: d) c) : Tests (close x) q <-> Tests x q := by
  constructor
  . exact testsAntitone (enter checkedRun)
  . intro test
    exact .intro test.1 (fun p member => member.2 q test)

theorem closeClosed {a} (x : Predicate h a) : Closed (close x) := by
  intro g p member
  refine .intro member.1 ?_
  intro d c q test
  exact member.2 q (.intro test.1 (fun r hr => hr.2 q test))

theorem closeLeast {a} {x y : Predicate h a} (closed : Closed y) (below : Included x y) :
    Included (close x) y := fun p member => closed p (closeMono below p member)

/-- The termination field concerns members only. It does not assume that
    every accepted proof terminates, or that arbitrary cuts terminate. -/
structure Saturated (h : History S N P G) (a : Formula S N P G) where
  predicate : Predicate h a
  membersTerminate : AllTerminate predicate
  closed : Closed predicate

def Saturated.closure {a} (x : Predicate h a) (checkedRun : AllTerminate x) : Saturated h a :=
  .mk (close x) (closeTerminates checkedRun) (closeClosed x)

theorem Saturated.reflects {a g} (x : Saturated h a) (p : Tree .full h g a)
    (member : x.predicate p) : Acc Next p :=
  terminatesAccessible p (x.membersTerminate p member).2

theorem Saturated.success {a g} (x : Saturated h a) (p : Tree .full h g a)
    (member : x.predicate p) : Exists fun fuel => Exists fun q => p.eliminateCutsWithin fuel = some q :=
  (terminates_iff_success p (x.membersTerminate p member).1).mp (x.membersTerminate p member).2

/-- Bound even an empty intersection by the pole. Otherwise an empty family
    would contain rejected and looping trees. -/
def intersection {a} {I : Sort _} (x : I -> Predicate h a) : Predicate h a :=
  fun p => CheckedTerminating p /\ forall i, x i p

theorem intersectionTerminates {a} {I : Sort _} (x : I -> Predicate h a) :
    AllTerminate (intersection x) := fun _ member => member.1

theorem intersectionClosed {a} {I : Sort _} {x : I -> Predicate h a}
    (closed : forall i, Closed (x i)) : Closed (intersection x) := by
  intro g p member
  refine .intro (closeTerminates (intersectionTerminates x) p member) ?_
  intro i
  exact closed i p (closeMono (fun _ value => value.2 i) p member)

def Saturated.intersection {a} {I : Sort _} (x : I -> Saturated h a) : Saturated h a :=
  .mk (Candidates.intersection (fun i => (x i).predicate))
    (intersectionTerminates _) (intersectionClosed (fun i => (x i).closed))

/-- The largest terminating candidate is inhabited without asserting that
    arbitrary accepted trees belong to it. Its members still need a finite
    strategy-success proof. -/
def terminatingCandidate (h : History S N P G) (a : Formula S N P G) : Saturated h a :=
  .mk CheckedTerminating (fun _ member => member) (closeTerminates (fun _ member => member))

/-- A test against the maximal terminating candidate tests every saturated
    candidate. This keeps the pole visible when an elimination rule must work
    for arbitrary candidate families. -/
theorem tests_of_terminatingCandidate {a d c} {x : Saturated h a}
    (q : Tree .full h (a :: d) c)
    (test : Tests (terminatingCandidate h a).predicate q) :
    Tests x.predicate q :=
  .intro test.1 (fun p member => test.2 p (x.membersTerminate p member))

/-- A concrete seed at every history and formula. No cut-existence theorem
    or global termination result is needed to build its saturation. -/
def cutFree {a} : Predicate h a := fun p => p.check = true /\ p.hasCut = false

theorem cutFreeTerminates {a : Formula S N P G} : AllTerminate (cutFree (h := h) (a := a)) :=
  fun p member => .intro member.1 (terminatesOfCutFree p member.2)

def cutFreeCandidate (h : History S N P G) (a : Formula S N P G) : Saturated h a :=
  .closure cutFree cutFreeTerminates

theorem cutFreeMember {a g} (p : Tree .full h g a) (accepted : p.check = true) (no : p.hasCut = false) :
    (cutFreeCandidate h a).predicate p := enter cutFreeTerminates p (.intro accepted no)

theorem identityMember (h : History S N P G) (a : Formula S N P G) :
    (cutFreeCandidate h a).predicate (.id : Tree .full h [a] a) := cutFreeMember .id rfl rfl

/-- Identity is reducible for every saturated candidate. Requiring the
    tests to terminate covers the empty seed without a global termination
    assumption. -/
theorem identityClose {a} (x : Predicate h a) : close x (.id : Tree .full h [a] a) :=
  .intro rfl (fun q test => (terminatesCutLeftIdentity_iff q).mpr test.1.2)

theorem Saturated.identityMember {a} (x : Saturated h a) : x.predicate (.id : Tree .full h [a] a) :=
  x.closed .id (identityClose x.predicate)

theorem testTerminates {a d c} {x : Predicate h a} (q : Tree .full h (a :: d) c)
    (test : Tests x q) : CheckedTerminating q := test.1

/-- Arbitrary intersections are greatest lower bounds among candidates.
    The explicit pole bound also handles the empty family. -/
theorem Saturated.intersectionBelow {a} {I : Sort _} (x : I -> Saturated h a) (i : I) :
    Included (Saturated.intersection x).predicate (x i).predicate := fun _ member => member.2 i

theorem Saturated.intersectionGreatest {a} {I : Sort _} (x : I -> Saturated h a)
    (y : Saturated h a) (below : forall i, Included y.predicate (x i).predicate) :
    Included y.predicate (Saturated.intersection x).predicate :=
  fun p member => .intro (y.membersTerminate p member) (fun i => below i p member)


end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates
