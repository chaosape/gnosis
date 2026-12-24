import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Syntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

mutual
  theorem closedVariance {G} (a : Kernel.Predicate.Template S N P G) (h : closed a = true)
      (signs : Kernel.Predicate.Directions P) (positive : Bool) : a.checkVariance signs positive = true := by
    match a with
    | .hole _ _ => cases h
    | .fixed _ => rfl
    | .tensor a b | .conj a b | .plus a b =>
      exact Bool.and_eq_true_iff.mpr (.intro (closedVariance a (Bool.and_eq_true_iff.mp h).1 signs positive)
        (closedVariance b (Bool.and_eq_true_iff.mp h).2 signs positive))
    | .lolli a b =>
      exact Bool.and_eq_true_iff.mpr (.intro (closedVariance a (Bool.and_eq_true_iff.mp h).1 signs (!positive))
        (closedVariance b (Bool.and_eq_true_iff.mp h).2 signs positive))
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact closedVariance a h signs positive
    | .mu b _ => exact bodyClosedVariance b h signs positive
  theorem bodyClosedVariance {K G} (b : Kernel.Predicate.Definition S N P K G) (h : bodyClosed b = true)
      (signs : Kernel.Predicate.Directions P) (positive : Bool) : b.checkVariance signs positive = true := by
    match b with
    | .recur _ => rfl
    | .fixed a => exact closedVariance a h signs positive
    | .tensor a b | .conj a b | .plus a b =>
      exact Bool.and_eq_true_iff.mpr (.intro (bodyClosedVariance a (Bool.and_eq_true_iff.mp h).1 signs positive)
        (bodyClosedVariance b (Bool.and_eq_true_iff.mp h).2 signs positive))
    | .lolli a b =>
      exact Bool.and_eq_true_iff.mpr (.intro (closedVariance a (Bool.and_eq_true_iff.mp h).1 signs (!positive))
        (bodyClosedVariance b (Bool.and_eq_true_iff.mp h).2 signs positive))
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact bodyClosedVariance a h signs positive
end

theorem acceptedPositive {G} (a : Kernel.Predicate.Template S N P G) (h : accepted a = true) :
    a.checkVariance (fun _ => true) true = true := by
  match a with
  | .hole _ _ | .fixed _ => rfl
  | .tensor a b | .conj a b | .plus a b =>
    exact Bool.and_eq_true_iff.mpr (.intro (acceptedPositive a (Bool.and_eq_true_iff.mp h).1)
      (acceptedPositive b (Bool.and_eq_true_iff.mp h).2))
  | .lolli a b =>
    exact Bool.and_eq_true_iff.mpr (.intro (closedVariance a (Bool.and_eq_true_iff.mp h).1 _ false)
      (acceptedPositive b (Bool.and_eq_true_iff.mp h).2))
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact acceptedPositive a h
  | .mu b _ => exact bodyClosedVariance b h _ true
termination_by structural a

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering
