import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.BinaryTermination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CandidateReduction
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.EvaluationContext

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- The exact nested cuts and exchanges used by principal tensor reduction. -/
def tensorInteraction {g d e a b c} (p : Tree .full h g a) (q : Tree .full h d b)
    (r : Tree .full h (a :: b :: e) c) : Tree .full h (g ++ (d ++ e)) c :=
  .cut p (.exchange (Permutation.pullFront a d e)
    (.cut q (.exchange (Permutation.swap b a e) r)))

private theorem resultCastTerminates {g d c} {ok : Bool} (eq : g = d)
    (result : {out : Tree .full h g c // ok = true -> out.check = true})
    (finite : Terminates result.val) :
    Terminates (Eq.ndrec (motive := fun ctx =>
      {out : Tree .full h ctx c // ok = true -> out.check = true}) result eq).val := by
  cases eq
  exact finite

theorem tensorPrincipalTerminates {g d e a b c}
    (p : Tree .full h g a) (q : Tree .full h d b) (r : Tree .full h (a :: b :: e) c)
    (hp : p.hasCut = false) (hq : q.hasCut = false) (hr : r.hasCut = false)
    (reduct : Terminates (tensorInteraction p q r)) :
    Terminates (.cut (.tensorR p q) (.tensorL r)) := by
  apply (nextTerminates_iff (p := .cut (.tensorR p q) (.tensorL r)) (.intro rfl rfl)).mp
  rw [Tree.sweep]
  simp only [Tree.hasCut, hp, hq, hr, Bool.or_self, Bool.false_eq_true, dite_false]
  exact resultCastTerminates _ _ reduct

/-- After both supplied resources are cut-free, evaluation of the continuation
    is followed through both nested cuts and both occurrence permutations. -/
def tensorEvaluation {g d e a b c} (p : Tree .full h g a) (q : Tree .full h d b)
    (hp : p.hasCut = false) (hq : q.hasCut = false) :
    EvaluationContext h h (a :: b :: e) (g ++ (d ++ e)) c c :=
  (EvaluationContext.cutRight p hp).compose
    ((EvaluationContext.unary (UnarySweep.exchange (Permutation.pullFront a d e))).compose
      ((EvaluationContext.cutRight q hq).compose
        (EvaluationContext.unary (UnarySweep.exchange (Permutation.swap b a e)))))

namespace Candidates

/-- Tensor generators retain the exact context split, with multiplicity. -/
inductive TensorSeed {a b : Formula S N P G} (x : Saturated h a) (y : Saturated h b) :
    {g : Context S N P G} -> Tree .full h g (.tensor a b) -> Prop where
  | intro {g d} (p : Tree .full h g a) (q : Tree .full h d b) :
      x.predicate p -> y.predicate q -> TensorSeed x y (.tensorR p q)

theorem tensorSeedTerminates {a b} (x : Saturated h a) (y : Saturated h b) :
    AllTerminate (TensorSeed x y) := by
  intro g p member
  cases member with
  | intro left right hl hr =>
    have nl := x.membersTerminate left hl
    have nr := y.membersTerminate right hr
    exact .intro (Bool.and_eq_true_iff.mpr (.intro nl.1 nr.1))
      (BinarySweep.tensorR.terminates left right nl.2 nr.2)

def tensor {a b} (x : Saturated h a) (y : Saturated h b) : Saturated h (.tensor a b) :=
  .closure (TensorSeed x y) (tensorSeedTerminates x y)

theorem tensorIntro {g d a b} (x : Saturated h a) (y : Saturated h b)
    (p : Tree .full h g a) (q : Tree .full h d b) (hp : x.predicate p) (hq : y.predicate q) :
    (tensor x y).predicate (.tensorR p q) :=
  enter (tensorSeedTerminates x y) _ (.intro p q hp hq)

/-- The premise of tensor elimination accepts two independently supplied
    resources. Its operational substitution is the reducer's exact nested cut. -/
def TensorTest {e a b c} (x : Saturated h a) (y : Saturated h b)
    (r : Tree .full h (a :: b :: e) c) : Prop :=
  CheckedTerminating r /\ forall {g d} (p : Tree .full h g a) (q : Tree .full h d b),
    x.predicate p -> y.predicate q -> Terminates (tensorInteraction p q r)

theorem tensorTest {e a b c} (x : Saturated h a) (y : Saturated h b)
    (r : Tree .full h (a :: b :: e) c) (test : TensorTest x y r) :
    Tests (tensor x y).predicate (.tensorL r) := by
  apply (testsClose_iff (tensorSeedTerminates x y) (.tensorL r)).mpr
  refine .intro (.intro test.1.1 (UnarySweep.tensorL.terminates r test.1.2)) ?_
  intro context producer member
  cases member with
  | intro p q hp hq =>
    have pn := x.membersTerminate p hp
    have qn := y.membersTerminate q hq
    let .intro n producerDone := BinarySweep.tensorR.terminates p q pn.2 qn.2
    let .intro m consumerDone := test.1.2
    rw [BinarySweep.tensorR.reduce, BinarySweep.tensorR.hasCut] at producerDone
    have pieces := Bool.or_eq_false_iff.mp producerDone
    have pm := (x.reduceMember_iff p n pn.1).mpr hp
    have qm := (y.reduceMember_iff q n qn.1).mpr hq
    have initial := test.2 (p.reduce n).val (q.reduce n).val pm qm
    have interaction := ((tensorEvaluation (e := e) (c := c) (p.reduce n).val
      (q.reduce n).val pieces.1 pieces.2).reduceTerminates_iff r m).mpr initial
    apply (cutReduceLeftTerminates_iff (.tensorR p q) (.tensorL r) n).mp
    rw [show ((Tree.tensorR p q).reduce n).val = .tensorR (p.reduce n).val (q.reduce n).val from
      BinarySweep.tensorR.reduce p q n]
    apply (cutReduceRightTerminates_iff _ (.tensorL r) m
      (terminatesOfCutFree (.tensorR (p.reduce n).val (q.reduce n).val) producerDone)).mp
    rw [show ((Tree.tensorL r).reduce m).val = .tensorL (r.reduce m).val from
      UnarySweep.tensorL.reduce r m]
    exact tensorPrincipalTerminates _ _ _ pieces.1 pieces.2 consumerDone interaction

end Candidates
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
