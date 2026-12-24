import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates.Representation
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.VarianceSyntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
open Kernel.Phase
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Requested inclusion directions for world-indexed predicate valuations. -/
def Candidates.Directed (signs : Directions P) (rho eta : Candidates.Valuation S N P) : Prop :=
  forall {K} (i : Slot P K), if signs i then
    (Included (rho i) (eta i))
  else (Included (eta i) (rho i))

mutual
  def Template.CandidateRelated (rho eta : Candidates.Valuation S N P) {G} (a : Template S N P G) : Prop :=
    match a with
    | .hole i _ => Included (rho i) (eta i)
    | .fixed _ => True
    | .tensor a b | .conj a b | .plus a b => a.CandidateRelated rho eta /\ b.CandidateRelated rho eta
    | .lolli a b => a.CandidateRelated eta rho /\ b.CandidateRelated rho eta
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => a.CandidateRelated rho eta
    | .mu b _ => b.CandidateRelated rho eta
  def Definition.CandidateRelated (rho eta : Candidates.Valuation S N P) {K G} (a : Definition S N P K G) : Prop :=
    match a with
    | .recur _ => True
    | .fixed a => a.CandidateRelated rho eta
    | .tensor a b | .conj a b | .plus a b => a.CandidateRelated rho eta /\ b.CandidateRelated rho eta
    | .lolli a b => a.CandidateRelated eta rho /\ b.CandidateRelated rho eta
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => a.CandidateRelated rho eta
end


mutual
  theorem Template.candidateVarianceRelated {G} (a : Template S N P G) (signs : Directions P)
      {rho eta : Candidates.Valuation S N P} (h : Candidates.Directed signs rho eta) :
      (a.checkVariance signs true = true -> a.CandidateRelated rho eta) /\
      (a.checkVariance signs false = true -> a.CandidateRelated eta rho) := by
    match a with
    | .hole i args =>
      constructor
      . intro checked
        have eq : signs i = true := by simpa only [Template.checkVariance, beq_iff_eq] using checked
        have result := h i
        simp only [eq, ite_true] at result
        exact @result
      . intro checked
        have eq : signs i = false := by simpa only [Template.checkVariance, beq_iff_eq] using checked
        have result := h i
        simp only [eq, Bool.false_eq_true, ite_false] at result
        exact @result
    | .fixed a => exact .intro (fun _ => True.intro) (fun _ => True.intro)
    | .tensor a b | .conj a b | .plus a b =>
      have ha := Template.candidateVarianceRelated a signs h
      have hb := Template.candidateVarianceRelated b signs h
      exact .intro (fun checked => .intro (ha.left (Bool.and_eq_true_iff.mp checked).left) (hb.left (Bool.and_eq_true_iff.mp checked).right))
        (fun checked => .intro (ha.right (Bool.and_eq_true_iff.mp checked).left) (hb.right (Bool.and_eq_true_iff.mp checked).right))
    | .lolli a b =>
      have ha := Template.candidateVarianceRelated a signs h
      have hb := Template.candidateVarianceRelated b signs h
      exact .intro (fun checked => .intro (ha.right (Bool.and_eq_true_iff.mp checked).left) (hb.left (Bool.and_eq_true_iff.mp checked).right))
        (fun checked => .intro (ha.left (Bool.and_eq_true_iff.mp checked).left) (hb.right (Bool.and_eq_true_iff.mp checked).right))
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact Template.candidateVarianceRelated a signs h
    | .mu b args => exact Definition.candidateVarianceRelated b signs h
  theorem Definition.candidateVarianceRelated {K G} (a : Definition S N P K G) (signs : Directions P)
      {rho eta : Candidates.Valuation S N P} (h : Candidates.Directed signs rho eta) :
      (a.checkVariance signs true = true -> a.CandidateRelated rho eta) /\
      (a.checkVariance signs false = true -> a.CandidateRelated eta rho) := by
    match a with
    | .recur args => exact .intro (fun _ => True.intro) (fun _ => True.intro)
    | .fixed a => exact Template.candidateVarianceRelated a signs h
    | .tensor a b | .conj a b | .plus a b =>
      have ha := Definition.candidateVarianceRelated a signs h
      have hb := Definition.candidateVarianceRelated b signs h
      exact .intro (fun checked => .intro (ha.left (Bool.and_eq_true_iff.mp checked).left) (hb.left (Bool.and_eq_true_iff.mp checked).right))
        (fun checked => .intro (ha.right (Bool.and_eq_true_iff.mp checked).left) (hb.right (Bool.and_eq_true_iff.mp checked).right))
    | .lolli a b =>
      have ha := Template.candidateVarianceRelated a signs h
      have hb := Definition.candidateVarianceRelated b signs h
      exact .intro (fun checked => .intro (ha.right (Bool.and_eq_true_iff.mp checked).left) (hb.left (Bool.and_eq_true_iff.mp checked).right))
        (fun checked => .intro (ha.left (Bool.and_eq_true_iff.mp checked).left) (hb.right (Bool.and_eq_true_iff.mp checked).right))
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact Definition.candidateVarianceRelated a signs h
end

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
