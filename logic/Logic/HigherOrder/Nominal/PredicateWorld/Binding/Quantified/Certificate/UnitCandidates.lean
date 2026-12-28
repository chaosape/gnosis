import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CandidateReduction
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ConstructorTermination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- The principal unit cut of `oneR` against `oneL` reduces to the premise in
    one sweep when both sides are already cut-free. The empty producer context
    makes `[] ++ d` definitionally `d`, so no context cast is needed. -/
theorem onePrincipalTerminates {d c} (q : Tree .full h d c) (hq : q.hasCut = false)
    (reduct : Terminates q) :
    Terminates (.cut (.oneR : Tree .full h [] (Formula.fixed .one)) (.oneL q)) := by
  have step : Next q (.cut (.oneR : Tree .full h [] (Formula.fixed .one)) (.oneL q)) := by
    refine .intro ?_ ?_
    case refine_1 => simp [Tree.hasCut]
    case refine_2 =>
      rw [Tree.sweep]
      have hOneR : (.oneR : Tree .full h [] (Formula.fixed .one)).hasCut = false := rfl
      have hOneLq : (Tree.oneL q).hasCut = q.hasCut := rfl
      have left : Not ((.oneR : Tree .full h [] (Formula.fixed .one)).hasCut = true) := by
        rw [hOneR]
        exact Bool.noConfusion
      have right : Not ((Tree.oneL q).hasCut = true) := by
        rw [hOneLq, hq]
        exact Bool.noConfusion
      rw [dite_eq_right left, dite_eq_right right]
      rfl
  exact (nextTerminates_iff step).mp reduct

namespace Candidates

/-- The multiplicative unit is introduced by `oneR` at the empty linear
    context. The family index fixes that context, so the seed is precise. -/
inductive OneSeed : {g : Context S N P G} -> Tree .full h g (Formula.fixed .one) -> Prop where
  | intro : OneSeed (g := []) (.oneR : Tree .full h [] (Formula.fixed .one))

theorem oneSeedTerminates : AllTerminate (OneSeed (h := h)) := by
  intro g p member
  cases member with
  | intro =>
    exact .intro rfl (terminatesOfCutFree .oneR rfl)

/-- The saturated candidate interpreting the multiplicative unit `one`. -/
def one : Saturated h (Formula.fixed .one) :=
  .closure OneSeed oneSeedTerminates

theorem oneIntro : one.predicate (.oneR : Tree .full h [] (Formula.fixed .one)) :=
  enter oneSeedTerminates _ .intro

/-- `oneL` is a test of the unit candidate when its premise is terminating.
    The principal cut of the seed `oneR` against `oneL` reduces to the
    premise, so termination of the premise suffices. -/
theorem oneTest {d c} (q : Tree .full h d c) (checkedRun : CheckedTerminating q) :
    Tests one.predicate (.oneL q) := by
  apply (testsClose_iff oneSeedTerminates (.oneL q)).mpr
  refine .intro (.intro checkedRun.1 (UnarySweep.oneL.terminates q checkedRun.2)) ?_
  intro g producer member
  cases member with
  | intro =>
    let .intro m qDone := checkedRun.2
    apply (cutReduceRightTerminates_iff (.oneR : Tree .full h [] (Formula.fixed .one)) (.oneL q) m
      (terminatesOfCutFree .oneR rfl)).mp
    have hred : ((Tree.oneL q).reduce m).val = Tree.oneL (q.reduce m).val := by
      simpa [UnarySweep.oneL] using UnarySweep.oneL.reduce q m
    rw [hred]
    exact onePrincipalTerminates (q.reduce m).val qDone (terminatesOfCutFree _ qDone)

end Candidates
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
