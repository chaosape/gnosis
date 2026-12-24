import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Proof
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.VarianceSyntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}


def Directed (signs : Directions P) (rho eta : Assignment S N P) : Prop :=
  forall {K} (i : Slot P K), if signs i then CutFree (parameterWorld K) [rho i] (eta i)
    else CutFree (parameterWorld K) [eta i] (rho i)


mutual
  theorem Template.varianceRelated {G} (a : Template S N P G) (signs : Directions P)
      {rho eta : Assignment S N P} (h : Directed signs rho eta) :
      (a.checkVariance signs true = true -> a.Related rho eta) /\
      (a.checkVariance signs false = true -> a.Related eta rho) := by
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
      have ha := Template.varianceRelated a signs h
      have hb := Template.varianceRelated b signs h
      exact .intro (fun checked => .intro (ha.left (Bool.and_eq_true_iff.mp checked).left) (hb.left (Bool.and_eq_true_iff.mp checked).right))
        (fun checked => .intro (ha.right (Bool.and_eq_true_iff.mp checked).left) (hb.right (Bool.and_eq_true_iff.mp checked).right))
    | .lolli a b =>
      have ha := Template.varianceRelated a signs h
      have hb := Template.varianceRelated b signs h
      exact .intro (fun checked => .intro (ha.right (Bool.and_eq_true_iff.mp checked).left) (hb.left (Bool.and_eq_true_iff.mp checked).right))
        (fun checked => .intro (ha.left (Bool.and_eq_true_iff.mp checked).left) (hb.right (Bool.and_eq_true_iff.mp checked).right))
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact Template.varianceRelated a signs h
    | .mu b args => exact Definition.varianceRelated b signs h
  theorem Definition.varianceRelated {K G} (a : Definition S N P K G) (signs : Directions P)
      {rho eta : Assignment S N P} (h : Directed signs rho eta) :
      (a.checkVariance signs true = true -> a.Related rho eta) /\
      (a.checkVariance signs false = true -> a.Related eta rho) := by
    match a with
    | .recur args => exact .intro (fun _ => True.intro) (fun _ => True.intro)
    | .fixed a => exact Template.varianceRelated a signs h
    | .tensor a b | .conj a b | .plus a b =>
      have ha := Definition.varianceRelated a signs h
      have hb := Definition.varianceRelated b signs h
      exact .intro (fun checked => .intro (ha.left (Bool.and_eq_true_iff.mp checked).left) (hb.left (Bool.and_eq_true_iff.mp checked).right))
        (fun checked => .intro (ha.right (Bool.and_eq_true_iff.mp checked).left) (hb.right (Bool.and_eq_true_iff.mp checked).right))
    | .lolli a b =>
      have ha := Template.varianceRelated a signs h
      have hb := Definition.varianceRelated b signs h
      exact .intro (fun checked => .intro (ha.right (Bool.and_eq_true_iff.mp checked).left) (hb.left (Bool.and_eq_true_iff.mp checked).right))
        (fun checked => .intro (ha.left (Bool.and_eq_true_iff.mp checked).left) (hb.right (Bool.and_eq_true_iff.mp checked).right))
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact Definition.varianceRelated a signs h
end

theorem Template.varianceMap {G} (a : Template S N P G) (signs : Directions P)
    (checked : a.checkVariance signs true = true) {rho eta : Assignment S N P}
    (h : Directed signs rho eta) (w : Equational.World S N G) :
    CutFree w [a.instantiate rho] (a.instantiate eta) :=
  a.mapProof ((a.varianceRelated signs h).left checked) w

theorem Template.positiveMap {G} (a : Template S N P G)
    (checked : a.checkVariance (fun _ => true) true = true) {rho eta : Assignment S N P}
    (h : UniformLe rho eta) (w : Equational.World S N G) :
    CutFree w [a.instantiate rho] (a.instantiate eta) := a.varianceMap _ checked h w

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
