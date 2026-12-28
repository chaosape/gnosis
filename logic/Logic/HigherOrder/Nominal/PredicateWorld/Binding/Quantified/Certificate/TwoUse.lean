import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CandidateReduction
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.EvaluationContext

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- Two independent producers plugged into the same two-use continuation.
    This is the interaction used by reusable contraction, with the first
    producer retained outside the evaluated inner cut. -/
def twoUseInteraction {g d e a c} (p : Tree .full h g a) (q : Tree .full h d a)
    (r : Tree .full h (a :: a :: e) c) : Tree .full h (g ++ (d ++ e)) c :=
  .cut p (.exchange (Permutation.pullFront a d e) (.cut q r))

/-- The executable evaluation context of `twoUseInteraction`. A cut-free
    producer and second producer let a bounded run reduce only the two-use
    continuation. -/
def twoUseEvaluation {g d e a c} (p : Tree .full h g a) (q : Tree .full h d a)
    (hp : p.hasCut = false) (hq : q.hasCut = false) :
    EvaluationContext h h (a :: a :: e) (g ++ (d ++ e)) c c :=
  (EvaluationContext.cutRight p hp).compose
    ((EvaluationContext.unary (UnarySweep.exchange (Permutation.pullFront a d e))).compose
      (EvaluationContext.cutRight q hq))

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
