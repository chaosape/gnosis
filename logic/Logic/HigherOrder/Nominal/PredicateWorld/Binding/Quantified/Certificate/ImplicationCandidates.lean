import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.BinaryTermination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CandidateReduction

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

private theorem resultCastTerminates {g d c} {ok : Bool} (eq : g = d)
    (result : {out : Tree .full h g c // ok = true -> out.check = true})
    (finite : Terminates result.val) :
    Terminates (Eq.ndrec (motive := fun ctx =>
      {out : Tree .full h ctx c // ok = true -> out.check = true}) result eq).val := by
  cases eq
  exact finite

/-- Principal implication expansion retains both nested cuts and the context
    exchange prescribed by the executable reducer. -/
theorem implicationPrincipalTerminates {g d e a b c}
    (p : Tree .full h (a :: g) b) (q : Tree .full h d a) (r : Tree .full h (b :: e) c)
    (hp : p.hasCut = false) (hq : q.hasCut = false) (hr : r.hasCut = false)
    (reduct : Terminates (.cut (.cut q p) r)) :
    Terminates (.cut (.lolliR p) (.lolliL q r)) := by
  apply (nextTerminates_iff (p := .cut (.lolliR p) (.lolliL q r)) (.intro rfl rfl)).mp
  rw [Tree.sweep]
  simp only [Tree.hasCut, hp, hq, hr, Bool.or_self, Bool.false_eq_true, dite_false]
  apply resultCastTerminates
  exact (UnarySweep.exchange _).terminates _ reduct

namespace Candidates

/-- A body realizes implication when applying it to every domain realizer
    gives a codomain realizer. The quantified domain is an arbitrary candidate. -/
def FunctionBody {g a b} (x : Saturated h a) (y : Saturated h b)
    (body : Tree .full h (a :: g) b) : Prop :=
  body.check = true /\ forall {d} (argument : Tree .full h d a),
    x.predicate argument -> y.predicate (.cut argument body)

theorem functionBodyTerminates {g a b} (x : Saturated h a) (y : Saturated h b)
    (body : Tree .full h (a :: g) b) (realizes : FunctionBody x y body) : CheckedTerminating body := by
  have applied := y.membersTerminate (.cut .id body) (realizes.2 .id x.identityMember)
  exact .intro realizes.1 (cutConsumerTerminates .id body applied.2)

def implicationSeed {a b} (x : Saturated h a) (y : Saturated h b) : Predicate h (.lolli a b) :=
  fun {g} p => Exists fun body : Tree .full h (a :: g) b =>
    p = .lolliR body /\ FunctionBody x y body

theorem implicationSeedTerminates {a b} (x : Saturated h a) (y : Saturated h b) :
    AllTerminate (implicationSeed x y) := by
  intro g p member
  let .intro body pair := member
  cases pair.1
  have checkedRun := functionBodyTerminates x y body pair.2
  exact .intro checkedRun.1 (UnarySweep.lolliR.terminates body checkedRun.2)

def implication {a b} (x : Saturated h a) (y : Saturated h b) : Saturated h (.lolli a b) :=
  .closure (implicationSeed x y) (implicationSeedTerminates x y)

theorem implicationIntro {g a b} (x : Saturated h a) (y : Saturated h b)
    (p : Tree .full h (a :: g) b) (realizes : FunctionBody x y p) :
    (implication x y).predicate (.lolliR p) :=
  enter (implicationSeedTerminates x y) _ (.intro p (.intro rfl realizes))

/-- Implication elimination is a test of the saturated interpretation, not
    merely of literal introduction trees. All side contexts retain order and
    multiplicity through the reducer's explicit exchange. -/
theorem implicationTest {d e a b c} (x : Saturated h a) (y : Saturated h b)
    (q : Tree .full h d a) (r : Tree .full h (b :: e) c)
    (argument : x.predicate q) (continuation : Tests y.predicate r) :
    Tests (implication x y).predicate (.lolliL q r) := by
  apply (testsClose_iff (implicationSeedTerminates x y) (.lolliL q r)).mpr
  have qRun := x.membersTerminate q argument
  have consumerRun : CheckedTerminating (.lolliL q r) :=
    .intro (Bool.and_eq_true_iff.mpr (.intro qRun.1 continuation.1.1))
      (BinarySweep.lolliL.terminates q r qRun.2 continuation.1.2)
  refine .intro consumerRun ?_
  intro g producer member
  let .intro p pair := member
  cases pair.1
  have pRun := functionBodyTerminates x y p pair.2
  let .intro n producerDone := pRun.2
  let .intro m consumerDone := consumerRun.2
  rw [show ((Tree.lolliL q r).reduce m).val = .lolliL (q.reduce m).val (r.reduce m).val from
    BinarySweep.lolliL.reduce q r m] at consumerDone
  change ((q.reduce m).val.hasCut || (r.reduce m).val.hasCut) = false at consumerDone
  have pieces := Bool.or_eq_false_iff.mp consumerDone
  have qMember := (x.reduceMember_iff q m qRun.1).mpr argument
  have applied := pair.2.2 (q.reduce m).val qMember
  have qFinite := terminatesOfCutFree (q.reduce m).val pieces.1
  have bodyReduced := (y.cutReduceRightMember_iff (q.reduce m).val p n
    (y.membersTerminate _ applied).1 qFinite).mpr applied
  have tested := (continuation.reduce y.membersTerminate m).2 _ bodyReduced
  apply (cutReduceLeftTerminates_iff (.lolliR p) (.lolliL q r) n).mp
  rw [show ((Tree.lolliR p).reduce n).val = .lolliR (p.reduce n).val from
    UnarySweep.lolliR.reduce p n]
  apply (cutReduceRightTerminates_iff _ (.lolliL q r) m
    (terminatesOfCutFree (.lolliR (p.reduce n).val) producerDone)).mp
  rw [show ((Tree.lolliL q r).reduce m).val = .lolliL (q.reduce m).val (r.reduce m).val from
    BinarySweep.lolliL.reduce q r m]
  exact implicationPrincipalTerminates _ _ _ producerDone pieces.1 pieces.2 tested

/-- The ordinary identity function realizes every arbitrary domain candidate,
    including candidates not obtained by interpreting a formula. -/
theorem implicationIdentity {a} (x : Saturated h a) :
    (implication x x).predicate (.lolliR (.id : Tree .full h [a] a)) := by
  apply implicationIntro
  exact .intro rfl (fun p member => x.rightIdentityMember p member)

end Candidates
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
