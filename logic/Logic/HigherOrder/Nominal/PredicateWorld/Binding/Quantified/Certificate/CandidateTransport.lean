import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TransportLaws
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CandidateReduction

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Candidates

variable {P G Q H R J} {h : History S N P G} {k : History S N Q H} {l : History S N R J}
    {g d : Context S N P G} {a c : Formula S N P G}

theorem cutAccepted (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (hp : p.check = true) (hq : q.check = true) : (Tree.cut p q).check = true := by
  simp only [Tree.check, fullMode, hp, hq, Bool.and_self]

theorem Saturated.agrees_iff (x : Saturated h a) {p r : Tree .full h g a}
    (eq : p.Agrees r) : x.predicate p <-> x.predicate r := by
  constructor
  . intro member
    apply x.closed
    refine .intro eq.2.1 ?_
    intro d c t test
    exact (eq.cut (.refl test.1.1)).terminates_iff.mp (test.2 p member)
  . intro member
    apply x.closed
    refine .intro eq.1 ?_
    intro d c t test
    exact (eq.cut (.refl test.1.1)).terminates_iff.mpr (test.2 r member)

theorem Saturated.agreesTests_iff (x : Saturated h a) {q r : Tree .full h (a :: d) c}
    (eq : q.Agrees r) : Tests x.predicate q <-> Tests x.predicate r := by
  constructor
  . intro test
    refine .intro (.intro eq.2.1 (eq.terminates_iff.mp test.1.2)) ?_
    intro g p member
    exact (Tree.Agrees.cut (.refl (x.membersTerminate p member).1) eq).terminates_iff.mp (test.2 p member)
  . intro test
    refine .intro (.intro eq.1 (eq.terminates_iff.mpr test.1.2)) ?_
    intro g p member
    exact (Tree.Agrees.cut (.refl (x.membersTerminate p member).1) eq).terminates_iff.mpr (test.2 p member)

/-- The producer and its test may be transported independently. Their
    interaction still takes exactly the same route. -/
theorem cutTransport_iff (m : WorldMap h k) (p : Tree .full h g a)
    (q : Tree .full h (a :: d) c) (hp : p.check = true) (hq : q.check = true) :
    Terminates (Tree.cut (d := mapContext m d) (p.transport m).tree (q.transport m).tree) <->
      Terminates (Tree.cut p q) := by
  refine Tree.sameShape_terminates_iff _ _
    (cutAccepted _ _ (p.transportAccepted m hp) (q.transportAccepted m hq))
    (cutAccepted p q hp hq) ?_
  exact Skeleton.binary .cut (p.shape_transport m hp) (q.shape_transport m hq)

/-- Keep the exact image context, including order and multiplicity. -/
inductive Image (x : Saturated h a) (m : WorldMap h k) :
    {side : Context S N Q H} -> Tree .full k side (m.apply a) -> Prop where
  | mapped {src : Context S N P G} (p : Tree .full h src a) : x.predicate p -> Image x m (p.transport m).tree

theorem imageRun (x : Saturated h a) (m : WorldMap h k) : AllTerminate (Image x m) := by
  intro side q member
  cases member with
  | mapped p mem =>
    have ok := x.membersTerminate p mem
    exact .intro (p.transportAccepted m ok.1) ((p.transport_terminates_iff m ok.1).mpr ok.2)

/-- The least saturated target containing all transported members. -/
def Saturated.push (x : Saturated h a) (m : WorldMap h k) : Saturated k (m.apply a) :=
  .closure (Image x m) (imageRun x m)

theorem Saturated.transportMember (x : Saturated h a) (m : WorldMap h k)
    (p : Tree .full h g a) (mem : x.predicate p) : (x.push m).predicate (p.transport m).tree :=
  enter (imageRun x m) _ (.mapped p mem)

theorem Saturated.pushLeast (x : Saturated h a) (m : WorldMap h k) (y : Saturated k (m.apply a))
    (maps : forall {g} (p : Tree .full h g a), x.predicate p -> y.predicate (p.transport m).tree) :
    Included (x.push m).predicate y.predicate := by
  refine closeLeast (x := Image x m) y.closed ?_
  intro side q member
  cases member with
  | mapped p mem => exact maps p mem

theorem Saturated.transportTest (x : Saturated h a) (m : WorldMap h k)
    (q : Tree .full h (a :: d) c) (test : Tests x.predicate q) :
    Tests (d := mapContext m d) (x.push m).predicate (q.transport m).tree := by
  apply (testsClose_iff (imageRun x m) _).mpr
  refine .intro (.intro (q.transportAccepted m test.1.1)
    ((q.transport_terminates_iff m test.1.1).mpr test.1.2)) ?_
  intro side r member
  cases member with
  | mapped p mem =>
    exact (cutTransport_iff m p q (x.membersTerminate p mem).1 test.1.1).mpr (test.2 p mem)

/-- Reflection needs no inverse world map. Every source test is still
    a test after transport, even if substitution identifies formulas. -/
theorem Saturated.transportMember_iff (x : Saturated h a) (m : WorldMap h k)
    (p : Tree .full h g a) (ok : p.check = true) :
    (x.push m).predicate (p.transport m).tree <-> x.predicate p := by
  refine .intro ?_ (x.transportMember m p)
  intro mem
  apply x.closed
  refine .intro ok ?_
  intro d c q test
  exact (cutTransport_iff m p q ok test.1.1).mp ((x.transportTest m q test).2 _ mem)

theorem Saturated.transportTest_iff (x : Saturated h a) (m : WorldMap h k)
    (q : Tree .full h (a :: d) c) (ok : q.check = true) :
    Tests (d := mapContext m d) (x.push m).predicate (q.transport m).tree <->
      Tests x.predicate q := by
  refine .intro ?_ (x.transportTest m q)
  intro test
  refine .intro (.intro ok ((q.transport_terminates_iff m ok).mp test.1.2)) ?_
  intro g p mem
  exact (cutTransport_iff m p q (x.membersTerminate p mem).1 ok).mp
    (test.2 _ (x.transportMember m p mem))

/-- For an arbitrary target candidate, instantiation after any finite
    run tests the same membership as instantiation before the run. -/
theorem Saturated.transportReduce_iff (m : WorldMap h k) (x : Saturated k (m.apply a))
    (p : Tree .full h g a) (n : Nat) (ok : p.check = true) :
    x.predicate ((p.reduce n).val.transport m).tree <-> x.predicate (p.transport m).tree :=
  (x.agrees_iff (p.transport_reduce m n ok)).trans
    (x.reduceMember_iff _ n (p.transportAccepted m ok))

theorem Saturated.reduceTests_iff (x : Saturated h a) (q : Tree .full h (a :: d) c)
    (n : Nat) (ok : q.check = true) :
    Tests x.predicate (q.reduce n).val <-> Tests x.predicate q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [q.reduceSuccessor n, ih _ (q.sweepAccepted ok)]
    exact .intro (Tests.expand x.membersTerminate ok) (Tests.sweep x.membersTerminate)

theorem Saturated.transportReduceTests_iff (m : WorldMap h k) (x : Saturated k (m.apply a))
    (q : Tree .full h (a :: d) c) (n : Nat) (ok : q.check = true) :
    Tests (d := mapContext m d) x.predicate ((q.reduce n).val.transport m).tree <->
      Tests (d := mapContext m d) x.predicate (q.transport m).tree :=
  (x.agreesTests_iff (d := mapContext m d) (q.transport_reduce m n ok)).trans
    (x.reduceTests_iff _ n (q.transportAccepted m ok))

end Candidates

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
