import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.UnitCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ZeroConsume

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Candidates
variable {P G} {h : History S N P G}

/-- `zeroL` is an admissible constructor for every saturated candidate, not
    only for the candidate interpreting additive zero. Saturation reduces
    arbitrary terminating consumer tests to the checked zero-producer cut theorem. -/
theorem Saturated.zeroLeftMember {g : Context S N P G} {c : Formula S N P G}
    (x : Saturated h c) :
    x.predicate (Tree.zeroL : Tree .full h (Formula.fixed .zero :: g) c) := by
  apply x.closed
  refine .intro rfl ?_
  intro d e q test
  exact Tree.zeroL_cutTerminates q test.1.1 test.1.2

/-- The non-linear additive top contains every accepted proof whose actual
    runner terminates. The right introduction `topR` is accepted and has no
    cut, so it belongs to the candidate at every assumption context. -/
def top : Saturated h (Formula.fixed .top) := terminatingCandidate h (Formula.fixed .top)

theorem topIntro {g : Context S N P G} :
    top.predicate (.topR : Tree .full h g (Formula.fixed .top)) := by
  exact .intro rfl (terminatesOfCutFree _ rfl)

/-- Additive zero is the intersection of all saturated candidates. -/
def zero : Saturated h (Formula.fixed .zero) :=
  Saturated.intersection fun x : Saturated h (Formula.fixed .zero) => x

/-- The zero-left rule belongs to the additive-zero candidate itself. -/
theorem zeroLeftMember {g : Context S N P G} :
    zero.predicate (Tree.zeroL : Tree .full h
      (Formula.fixed .zero :: g) (Formula.fixed .zero)) := by
  refine .intro (.intro rfl (terminatesOfCutFree _ rfl)) ?_
  intro x
  exact x.zeroLeftMember

end Candidates
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
