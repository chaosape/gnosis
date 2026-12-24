import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.SemanticLaws
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.VarianceSyntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Each slot may denote any supported relation, not just a definable formula. -/
def SemanticDirected (M : Scoped.SupportedModel S N) (signs : Directions P) (rho eta : Valuation M P) : Prop :=
  forall {K} (i : Slot P K), if signs i then
    (forall env r, ((rho i).toFun env).predicate.toFun r -> ((eta i).toFun env).predicate.toFun r)
  else (forall env r, ((eta i).toFun env).predicate.toFun r -> ((rho i).toFun env).predicate.toFun r)

mutual
  def Template.SemanticallyRelated (M : Scoped.SupportedModel S N) (rho eta : Valuation M P) {G} (a : Template S N P G) : Prop :=
    match a with
    | .hole i _ => forall env r, ((rho i).toFun env).predicate.toFun r -> ((eta i).toFun env).predicate.toFun r
    | .fixed _ => True
    | .tensor a b | .conj a b | .plus a b => a.SemanticallyRelated M rho eta /\ b.SemanticallyRelated M rho eta
    | .lolli a b => a.SemanticallyRelated M eta rho /\ b.SemanticallyRelated M rho eta
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => a.SemanticallyRelated M rho eta
    | .mu b _ => b.SemanticallyRelated M rho eta
  def Definition.SemanticallyRelated (M : Scoped.SupportedModel S N) (rho eta : Valuation M P) {K G} (a : Definition S N P K G) : Prop :=
    match a with
    | .recur _ => True
    | .fixed a => a.SemanticallyRelated M rho eta
    | .tensor a b | .conj a b | .plus a b => a.SemanticallyRelated M rho eta /\ b.SemanticallyRelated M rho eta
    | .lolli a b => a.SemanticallyRelated M eta rho /\ b.SemanticallyRelated M rho eta
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => a.SemanticallyRelated M rho eta
end


mutual
  theorem Template.semanticVarianceRelated (M : Scoped.SupportedModel S N) {G} (a : Template S N P G) (signs : Directions P)
      {rho eta : Valuation M P} (h : SemanticDirected M signs rho eta) :
      (a.checkVariance signs true = true -> a.SemanticallyRelated M rho eta) /\
      (a.checkVariance signs false = true -> a.SemanticallyRelated M eta rho) := by
    match a with
    | .hole i args =>
      constructor
      . intro checked
        have eq : signs i = true := by simpa only [Template.checkVariance, beq_iff_eq] using checked
        have result := h i
        simp only [eq, ite_true] at result
        exact result
      . intro checked
        have eq : signs i = false := by simpa only [Template.checkVariance, beq_iff_eq] using checked
        have result := h i
        simp only [eq, Bool.false_eq_true, ite_false] at result
        exact result
    | .fixed a => exact .intro (fun _ => True.intro) (fun _ => True.intro)
    | .tensor a b | .conj a b | .plus a b =>
      have ha := Template.semanticVarianceRelated M a signs h
      have hb := Template.semanticVarianceRelated M b signs h
      exact .intro (fun checked => .intro (ha.left (Bool.and_eq_true_iff.mp checked).left) (hb.left (Bool.and_eq_true_iff.mp checked).right))
        (fun checked => .intro (ha.right (Bool.and_eq_true_iff.mp checked).left) (hb.right (Bool.and_eq_true_iff.mp checked).right))
    | .lolli a b =>
      have ha := Template.semanticVarianceRelated M a signs h
      have hb := Template.semanticVarianceRelated M b signs h
      exact .intro (fun checked => .intro (ha.right (Bool.and_eq_true_iff.mp checked).left) (hb.left (Bool.and_eq_true_iff.mp checked).right))
        (fun checked => .intro (ha.left (Bool.and_eq_true_iff.mp checked).left) (hb.right (Bool.and_eq_true_iff.mp checked).right))
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact Template.semanticVarianceRelated M a signs h
    | .mu b args => exact Definition.semanticVarianceRelated M b signs h
  theorem Definition.semanticVarianceRelated (M : Scoped.SupportedModel S N) {K G} (a : Definition S N P K G) (signs : Directions P)
      {rho eta : Valuation M P} (h : SemanticDirected M signs rho eta) :
      (a.checkVariance signs true = true -> a.SemanticallyRelated M rho eta) /\
      (a.checkVariance signs false = true -> a.SemanticallyRelated M eta rho) := by
    match a with
    | .recur args => exact .intro (fun _ => True.intro) (fun _ => True.intro)
    | .fixed a => exact Template.semanticVarianceRelated M a signs h
    | .tensor a b | .conj a b | .plus a b =>
      have ha := Definition.semanticVarianceRelated M a signs h
      have hb := Definition.semanticVarianceRelated M b signs h
      exact .intro (fun checked => .intro (ha.left (Bool.and_eq_true_iff.mp checked).left) (hb.left (Bool.and_eq_true_iff.mp checked).right))
        (fun checked => .intro (ha.right (Bool.and_eq_true_iff.mp checked).left) (hb.right (Bool.and_eq_true_iff.mp checked).right))
    | .lolli a b =>
      have ha := Template.semanticVarianceRelated M a signs h
      have hb := Definition.semanticVarianceRelated M b signs h
      exact .intro (fun checked => .intro (ha.right (Bool.and_eq_true_iff.mp checked).left) (hb.left (Bool.and_eq_true_iff.mp checked).right))
        (fun checked => .intro (ha.left (Bool.and_eq_true_iff.mp checked).left) (hb.right (Bool.and_eq_true_iff.mp checked).right))
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact Definition.semanticVarianceRelated M a signs h
end

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
