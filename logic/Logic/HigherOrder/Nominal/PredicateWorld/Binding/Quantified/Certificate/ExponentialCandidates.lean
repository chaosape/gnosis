import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CandidateReduction
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.EvaluationContext
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ReusableTermination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

def twoUseInteraction {g d e a c} (p : Tree .full h g a) (q : Tree .full h d a)
    (r : Tree .full h (a :: a :: e) c) : Tree .full h (g ++ (d ++ e)) c :=
  .cut p (.exchange (Permutation.pullFront a d e) (.cut q r))

def twoUseEvaluation {g d e a c} (p : Tree .full h g a) (q : Tree .full h d a)
    (hp : p.hasCut = false) (hq : q.hasCut = false) :
    EvaluationContext h h (a :: a :: e) (g ++ (d ++ e)) c c :=
  (EvaluationContext.cutRight p hp).compose
    ((EvaluationContext.unary (UnarySweep.exchange (Permutation.pullFront a d e))).compose
      (EvaluationContext.cutRight q hq))

theorem derelictPrincipalTerminates {g d a c} (p : Tree .full h g a)
    (q : Tree .full h (a :: d) c) (hp : p.hasCut = false) (hq : q.hasCut = false)
    (reduct : Terminates (.cut p q)) : Terminates (.cut (.promote p) (.derelict q)) := by
  apply (nextTerminates_iff (p := .cut (.promote p) (.derelict q))
    (q := (Tree.cut (.promote p) (.derelict q)).sweep.val) (.intro rfl rfl)).mp
  have left : Not (p.hasCut = true) := by rw [hp]; exact Bool.noConfusion
  have right : Not (q.hasCut = true) := by rw [hq]; exact Bool.noConfusion
  change Not ((Tree.promote p).hasCut = true) at left
  change Not ((Tree.derelict q).hasCut = true) at right
  rw [Tree.sweep, dite_eq_right left, dite_eq_right right]
  exact reduct

theorem weakenPrincipalTerminates {g d a c} (p : Tree .full h g a)
    (q : Tree .full h d c) (hp : p.hasCut = false) (hq : q.hasCut = false)
    (legal : reusable g = true) : Terminates (.cut (.promote p) (.weaken q)) := by
  apply (nextTerminates_iff (p := .cut (.promote p) (.weaken q))
    (q := (Tree.cut (.promote p) (.weaken q)).sweep.val) (.intro rfl rfl)).mp
  have left : Not (p.hasCut = true) := by rw [hp]; exact Bool.noConfusion
  have right : Not (q.hasCut = true) := by rw [hq]; exact Bool.noConfusion
  change Not ((Tree.promote p).hasCut = true) at left
  change Not ((Tree.weaken (A := a) q).hasCut = true) at right
  rw [Tree.sweep, dite_eq_right left, dite_eq_right right]
  change Terminates (p.reducePromotion (.weaken q)).val
  rw [Tree.reducePromotion, dite_eq_left legal]
  exact Tree.weakenReusableTerminates g legal q (terminatesOfCutFree q hq)

theorem contractPrincipalTerminates {g d a c} (p : Tree .full h g a)
    (q : Tree .full h (.bang a :: .bang a :: d) c)
    (hp : p.hasCut = false) (hq : q.hasCut = false) (legal : reusable g = true)
    (reduct : Terminates (twoUseInteraction (.promote p) (.promote p) q)) :
    Terminates (.cut (.promote p) (.contract q)) := by
  apply (nextTerminates_iff (p := .cut (.promote p) (.contract q))
    (q := (Tree.cut (.promote p) (.contract q)).sweep.val) (.intro rfl rfl)).mp
  have left : Not (p.hasCut = true) := by rw [hp]; exact Bool.noConfusion
  have right : Not (q.hasCut = true) := by rw [hq]; exact Bool.noConfusion
  change Not ((Tree.promote p).hasCut = true) at left
  change Not ((Tree.contract q).hasCut = true) at right
  rw [Tree.sweep, dite_eq_right left, dite_eq_right right]
  change Terminates (p.reducePromotion (.contract q)).val
  rw [Tree.reducePromotion, dite_eq_left legal]
  exact Tree.contractReusableTerminates g legal _ reduct

namespace Candidates

def exponentialSeed {a} (x : Saturated h a) : Predicate h (.bang a) := fun {g} p =>
  Exists fun body : Tree .full h g a => p = .promote body /\ reusable g = true /\ x.predicate body

theorem exponentialSeedNormalizing {a} (x : Saturated h a) : Normalizing (exponentialSeed x) := by
  intro g p member
  let .intro body pair := member
  cases pair.1
  have normal := x.normalizing body pair.2.2
  exact .intro (Bool.and_eq_true_iff.mpr (.intro pair.2.1 normal.1))
    (UnarySweep.promote.terminates body normal.2)

def exponential {a} (x : Saturated h a) : Saturated h (.bang a) :=
  .closure (exponentialSeed x) (exponentialSeedNormalizing x)

theorem exponentialIntro {g a} (x : Saturated h a) (p : Tree .full h g a)
    (legal : reusable g = true) (member : x.predicate p) :
    (exponential x).predicate (.promote p) :=
  enter (exponentialSeedNormalizing x) _ (.intro p (.intro rfl (.intro legal member)))

theorem exponentialDerelictTest {d a c} (x : Saturated h a)
    (q : Tree .full h (a :: d) c) (test : Tests x.predicate q) :
    Tests (exponential x).predicate (.derelict q) := by
  apply (testsClose_iff (exponentialSeedNormalizing x) (.derelict q)).mpr
  refine .intro (.intro test.1.1 (UnarySweep.derelict.terminates q test.1.2)) ?_
  intro g producer member
  let .intro p pair := member
  cases pair.1
  have normal := x.normalizing p pair.2.2
  let .intro n producerDone := normal.2
  let .intro m consumerDone := test.1.2
  have pm := (x.reduceMember_iff p n normal.1).mpr pair.2.2
  have interaction := (test.reduce x.normalizing m).2 _ pm
  apply (cutReduceLeftTerminates_iff (.promote p) (.derelict q) n).mp
  rw [show ((Tree.promote p).reduce n).val = .promote (p.reduce n).val from
    UnarySweep.promote.reduce p n]
  apply (cutReduceRightTerminates_iff _ (.derelict q) m
    (terminatesOfCutFree (.promote (p.reduce n).val) producerDone)).mp
  rw [show ((Tree.derelict q).reduce m).val = .derelict (q.reduce m).val from
    UnarySweep.derelict.reduce q m]
  exact derelictPrincipalTerminates _ _ producerDone consumerDone interaction

theorem exponentialWeakenTest {d a c} (x : Saturated h a)
    (q : Tree .full h d c) (normal : Normal q) :
    Tests (exponential x).predicate (.weaken q) := by
  apply (testsClose_iff (exponentialSeedNormalizing x) (.weaken q)).mpr
  refine .intro (.intro normal.1 (UnarySweep.weaken.terminates q normal.2)) ?_
  intro g producer member
  let .intro p pair := member
  cases pair.1
  let .intro n producerDone := (x.normalizing p pair.2.2).2
  let .intro m consumerDone := normal.2
  apply (cutReduceLeftTerminates_iff (.promote p) (.weaken q) n).mp
  rw [show ((Tree.promote p).reduce n).val = .promote (p.reduce n).val from
    UnarySweep.promote.reduce p n]
  apply (cutReduceRightTerminates_iff _ (.weaken q) m
    (terminatesOfCutFree (.promote (p.reduce n).val) producerDone)).mp
  rw [show ((Tree.weaken (A := a) q).reduce m).val = .weaken (q.reduce m).val from
    UnarySweep.weaken.reduce q m]
  exact weakenPrincipalTerminates _ _ producerDone consumerDone pair.2.1

/-- A continuation with two occurrences accepts two independent realizers.
    This premise is used with the same promoted realizer for contraction. -/
def TwoUseTest {d a c} (x : Saturated h a) (r : Tree .full h (a :: a :: d) c) : Prop :=
  Normal r /\ forall {g e} (p : Tree .full h g a) (q : Tree .full h e a),
    x.predicate p -> x.predicate q -> Terminates (twoUseInteraction p q r)

theorem exponentialContractTest {d a c} (x : Saturated h a)
    (q : Tree .full h (.bang a :: .bang a :: d) c) (test : TwoUseTest (exponential x) q) :
    Tests (exponential x).predicate (.contract q) := by
  apply (testsClose_iff (exponentialSeedNormalizing x) (.contract q)).mpr
  refine .intro (.intro test.1.1 (UnarySweep.contract.terminates q test.1.2)) ?_
  intro g producer member
  let .intro p pair := member
  cases pair.1
  have normal := x.normalizing p pair.2.2
  let .intro n producerDone := normal.2
  let .intro m consumerDone := test.1.2
  have pm := (x.reduceMember_iff p n normal.1).mpr pair.2.2
  have promoted := exponentialIntro x (p.reduce n).val pair.2.1 pm
  have initial := test.2 (.promote (p.reduce n).val) (.promote (p.reduce n).val) promoted promoted
  have interaction := ((twoUseEvaluation (e := d) (c := c) (.promote (p.reduce n).val)
    (.promote (p.reduce n).val) producerDone producerDone).reduceTerminates_iff q m).mpr initial
  apply (cutReduceLeftTerminates_iff (.promote p) (.contract q) n).mp
  rw [show ((Tree.promote p).reduce n).val = .promote (p.reduce n).val from
    UnarySweep.promote.reduce p n]
  apply (cutReduceRightTerminates_iff _ (.contract q) m
    (terminatesOfCutFree (.promote (p.reduce n).val) producerDone)).mp
  rw [show ((Tree.contract q).reduce m).val = .contract (q.reduce m).val from
    UnarySweep.contract.reduce q m]
  exact contractPrincipalTerminates _ _ producerDone consumerDone pair.2.1 interaction

end Candidates
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
