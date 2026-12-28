import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.LinearQuantifiedCuts
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.NeutralCuts
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ClosedValueCuts
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.BinaryTermination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.UnitCandidates

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- These are the cut-free interactions still needed for global termination.
    Both inputs may use the full quantified calculus at any history. -/
def RemainingCuts (S : Signature) (N : List (Ty S.arity)) : Prop :=
  forall {P G} {h : History S N P G} {g d a c}
    (p : Tree .full h g a) (q : Tree .full h (a :: d) c),
    p.check = true -> q.check = true -> p.hasCut = false -> q.hasCut = false ->
    Not (NeutralCuts.Head p.shape) -> Not (ClosedValueCuts.Value p.shape) ->
    Not (LinearQuantifiedCuts.Fragment (.cut p.shape q.shape)) ->
    Terminates (.cut p q)

/-- These producers satisfy every saturated candidate at their conclusion,
    including arbitrary predicate-parameter candidates. -/
theorem Candidates.Saturated.neutralMember {P G} {h : History S N P G} {g a}
    (x : Candidates.Saturated h a) (p : Tree .full h g a)
    (ap : p.check = true) (head : NeutralCuts.Head p.shape) : x.predicate p :=
  x.closed p (.intro ap (fun q test =>
    NeutralCuts.cutTerminates p head ap q test.1.1 test.1.2))

theorem Candidates.Saturated.closedValueMember {P G} {h : History S N P G} {g a}
    (x : Candidates.Saturated h a) (p : Tree .full h g a)
    (ap : p.check = true) (value : ClosedValueCuts.Value p.shape) : x.predicate p :=
  x.closed _ (.intro ap (fun q test => ClosedValueCuts.cutTerminates p value ap q test.1.1 test.1.2))

/-- Every accepted terminating continuation at the unit is a test. Thus a
    member of the unit candidate can be used by any such continuation. -/
theorem Candidates.oneTestOfTerminating {P G} {h : History S N P G} {d c}
    (q : Tree .full h (.fixed .one :: d) c) (checkedRun : Candidates.CheckedTerminating q) :
    Candidates.Tests Candidates.one.predicate q := by
  apply (Candidates.testsClose_iff Candidates.oneSeedTerminates q).mpr
  refine .intro checkedRun ?_
  intro g p seed
  cases seed
  exact ClosedValueCuts.cutTerminates (Tree.oneR (m := .full) (g := h)) .one rfl q checkedRun.1 checkedRun.2

private theorem cut_of_remaining (rest : RemainingCuts S N)
    {P G} {h : History S N P G} {g d a c}
    (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (hp : Candidates.CheckedTerminating p) (hq : Candidates.CheckedTerminating q) : Terminates (.cut p q) := by
  let .intro n pn := hp.2
  let .intro m qm := hq.2
  let p0 := (p.reduce n).val
  let q0 := (q.reduce m).val
  have ap := p.reduceAccepted n hp.1
  have aq := q.reduceAccepted m hq.1
  apply (cutReduceLeftTerminates_iff p q n).mp
  apply (cutReduceRightTerminates_iff p0 q m (terminatesOfCutFree _ pn)).mp
  by_cases head : NeutralCuts.Head p0.shape
  . exact NeutralCuts.cutTerminates p0 head ap q0 aq (terminatesOfCutFree _ qm)
  by_cases value : ClosedValueCuts.Value p0.shape
  . exact ClosedValueCuts.cutTerminates p0 value ap q0 aq (terminatesOfCutFree _ qm)
  by_cases linear : LinearQuantifiedCuts.Fragment (.cut p0.shape q0.shape)
  . exact accessibleTerminates _ (LinearQuantifiedCuts.accessible (.cut p0 q0)
      (Bool.and_eq_true_iff.mpr (.intro ap aq)) linear)
  exact rest p0 q0 ap aq pn qm head value linear

/-- All cuts in a shape have the indicated operand property. Structural
    wrappers and side branches are traversed without executing them. -/
def Skeleton.AllCuts (test : Skeleton -> Skeleton -> Prop) : Skeleton -> Prop
  | .cut p q => test p q /\ p.AllCuts test /\ q.AllCuts test
  | .tensorR p q | .lolliL p q | .withR p q | .plusL p q => p.AllCuts test /\ q.AllCuts test
  | .exchange _ p | .oneL p | .tensorL p | .lolliR p | .withL1 p | .withL2 p
  | .plusR1 p | .plusR2 p | .promote _ p | .derelict p | .weaken p | .contract p
  | .allR p | .allL p | .exR p | .exL p | .allPredR p | .allPredL p | .exPredR p
  | .exPredL p | .blockR _ p | .blockL _ p | .factR p | .factL p | .contractFact p
  | .rewrite _ p => p.AllCuts test
  | .id | .oneR | .topR _ | .zeroL _ | .facts _ | .absurdFacts _ _ => True

private theorem allCuts_true (p : Skeleton) : p.AllCuts (fun _ _ => True) := by
  induction p <;> simp_all [Skeleton.AllCuts]

theorem terminates_of_allCuts {test : Skeleton -> Skeleton -> Prop}
    (rule : forall {P G} {h : History S N P G} {g d a c}
      (p : Tree .full h g a) (q : Tree .full h (a :: d) c), test p.shape q.shape ->
      Candidates.CheckedTerminating p -> Candidates.CheckedTerminating q -> Terminates (.cut p q))
    {P G} {h : History S N P G} {g a} (p : Tree .full h g a)
    (ok : p.check = true) (checked : p.shape.AllCuts test) : Terminates p := by
  induction p with
  | id | oneR | topR | zeroL | facts | absurdFacts => exact terminatesOfCutFree _ rfl
  | cut p q ih jh =>
    let .intro ap aq := Bool.and_eq_true_iff.mp ok
    exact rule p q checked.1 (.intro ap (ih ap checked.2.1)) (.intro aq (jh aq checked.2.2))
  | tensorR p q ih jh =>
    let .intro ap aq := Bool.and_eq_true_iff.mp ok
    exact BinarySweep.tensorR.terminates p q (ih ap checked.1) (jh aq checked.2)
  | withR p q ih jh =>
    let .intro ap aq := Bool.and_eq_true_iff.mp ok
    exact BinarySweep.withR.terminates p q (ih ap checked.1) (jh aq checked.2)
  | lolliL p q ih jh =>
    let .intro ap aq := Bool.and_eq_true_iff.mp ok
    exact BinarySweep.lolliL.terminates p q (ih ap checked.1) (jh aq checked.2)
  | plusL p q ih jh =>
    let .intro ap aq := Bool.and_eq_true_iff.mp ok
    exact BinarySweep.plusL.terminates p q (ih ap checked.1) (jh aq checked.2)
  | exchange r p ih => exact (UnarySweep.exchange r).terminates p (ih ok checked)
  | oneL p ih => exact UnarySweep.oneL.terminates p (ih ok checked)
  | tensorL p ih => exact UnarySweep.tensorL.terminates p (ih ok checked)
  | lolliR p ih => exact UnarySweep.lolliR.terminates p (ih ok checked)
  | withL1 p ih => exact UnarySweep.withL1.terminates p (ih ok checked)
  | withL2 p ih => exact UnarySweep.withL2.terminates p (ih ok checked)
  | plusR1 p ih => exact UnarySweep.plusR1.terminates p (ih ok checked)
  | plusR2 p ih => exact UnarySweep.plusR2.terminates p (ih ok checked)
  | promote p ih => exact UnarySweep.promote.terminates p (ih (Bool.and_eq_true_iff.mp ok).2 checked)
  | derelict p ih => exact UnarySweep.derelict.terminates p (ih ok checked)
  | weaken p ih => exact UnarySweep.weaken.terminates p (ih ok checked)
  | contract p ih => exact UnarySweep.contract.terminates p (ih ok checked)
  | allR p ih => exact UnarySweep.allR.terminates p (ih ok checked)
  | allL v p ih => exact (UnarySweep.allL v).terminates p (ih ok checked)
  | exR v p ih => exact (UnarySweep.exR v).terminates p (ih ok checked)
  | exL p ih => exact UnarySweep.exL.terminates p (ih ok checked)
  | allPredR p ih => exact UnarySweep.allPredR.terminates p (ih ok checked)
  | allPredL v p ih => exact (UnarySweep.allPredL v).terminates p (ih ok checked)
  | exPredR v p ih => exact (UnarySweep.exPredR v).terminates p (ih ok checked)
  | exPredL p ih => exact UnarySweep.exPredL.terminates p (ih ok checked)
  | blockR p ih => exact (UnarySweep.blockR _).terminates p (ih ok checked)
  | blockL p ih => exact (UnarySweep.blockL _).terminates p (ih ok checked)
  | factR e p ih => exact (UnarySweep.factR e).terminates p (ih (Bool.and_eq_true_iff.mp ok).2 checked)
  | factL f p ih => exact (UnarySweep.factL f).terminates p (ih ok checked)
  | contractFact f p ih => exact (UnarySweep.contractFact f).terminates p (ih ok checked)
  | rewrite e p ih => exact (UnarySweep.rewrite e).terminates p (ih (Bool.and_eq_true_iff.mp ok).2 checked)

private theorem terminates_of_remaining (rest : RemainingCuts S N)
    {P G} {h : History S N P G} {g a} (p : Tree .full h g a)
    (ok : p.check = true) : Terminates p :=
  terminates_of_allCuts (fun p q _ => cut_of_remaining rest p q) p ok (allCuts_true _)

/-- The structural direction covers every certificate constructor. Only pairs
    of accepted cut-free premises outside the proved producer classes remain. -/
theorem acceptedAccessible_iff_remainingCuts :
    (forall {P G} {h : History S N P G} {g a} (p : Tree .full h g a),
      p.check = true -> Acc Next p) <-> RemainingCuts S N := by
  constructor
  . intro all _ _ _ _ _ _ _ p q ap aq _ _ _ _ _
    exact accessibleTerminates _ (all (.cut p q) (Bool.and_eq_true_iff.mpr (.intro ap aq)))
  . intro rest _ _ _ _ _ p ok
    exact terminatesAccessible _ (terminates_of_remaining rest p ok)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
