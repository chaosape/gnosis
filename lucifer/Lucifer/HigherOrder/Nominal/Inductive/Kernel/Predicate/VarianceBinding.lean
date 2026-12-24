import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Binding
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.VarianceSyntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

theorem Template.varianceSubstitution {G H} (a : Template S N P G) (sigma : Substitution S G H)
    (signs : Directions P) (positive : Bool) :
    (a.substitute sigma).checkVariance signs positive = a.checkVariance signs positive := by
  match a with
  | .hole i args | .fixed f | .mu b args => rfl
  | .tensor a b | .conj a b | .plus a b =>
    simp only [substitute, checkVariance, varianceSubstitution a, varianceSubstitution b]
  | .lolli a b => simp only [substitute, checkVariance, varianceSubstitution a, varianceSubstitution b]
  | .bang a | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substitute, checkVariance, varianceSubstitution a]
termination_by structural a

theorem Definition.varianceSubstitution {K G H} (a : Definition S N P K G) (sigma : Substitution S G H)
    (signs : Directions P) (positive : Bool) :
    (a.substitute sigma).checkVariance signs positive = a.checkVariance signs positive := by
  match a with
  | .recur args => rfl
  | .fixed a => exact a.varianceSubstitution sigma signs positive
  | .tensor a b | .conj a b | .plus a b =>
    simp only [substitute, checkVariance, varianceSubstitution a, varianceSubstitution b]
  | .lolli a b => simp only [substitute, checkVariance, Template.varianceSubstitution a, varianceSubstitution b]
  | .bang a | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substitute, checkVariance, varianceSubstitution a]
termination_by structural a

/- The direction assigned to each substituted slot composes with occurrence
   polarity. This is a syntactic certificate and uses no derivability theorem. -/
mutual
  theorem Template.varianceBind {G} (a : Template S N P G) (theta : Replacement S N P Q)
      (sourceSigns : Directions P) (targetSigns : Directions Q) (positive : Bool)
      (substitutions : forall {K} (i : Slot P K), (theta i).checkVariance targetSigns (sourceSigns i) = true)
      (checked : a.checkVariance sourceSigns positive = true) :
      (a.bind theta).checkVariance targetSigns positive = true := by
    match a with
    | .hole i args =>
      have same : sourceSigns i = positive := by simpa only [Template.checkVariance, beq_iff_eq] using checked
      simpa only [Template.bind, Template.varianceSubstitution, <- same] using substitutions i
    | .fixed f => rfl
    | .tensor a b | .conj a b | .plus a b =>
      have parts := Bool.and_eq_true_iff.mp checked
      exact Bool.and_eq_true_iff.mpr (.intro
        (Template.varianceBind a theta sourceSigns targetSigns positive substitutions parts.left)
        (Template.varianceBind b theta sourceSigns targetSigns positive substitutions parts.right))
    | .lolli a b =>
      have parts := Bool.and_eq_true_iff.mp checked
      exact Bool.and_eq_true_iff.mpr (.intro
        (Template.varianceBind a theta sourceSigns targetSigns (!positive) substitutions parts.left)
        (Template.varianceBind b theta sourceSigns targetSigns positive substitutions parts.right))
    | .bang a | .all s a | .ex s a | .nabla s allowed a =>
      exact Template.varianceBind a theta sourceSigns targetSigns positive substitutions checked
    | .mu b args => exact Definition.varianceBind b theta sourceSigns targetSigns positive substitutions checked
  theorem Definition.varianceBind {K G} (a : Definition S N P K G) (theta : Replacement S N P Q)
      (sourceSigns : Directions P) (targetSigns : Directions Q) (positive : Bool)
      (substitutions : forall {J} (i : Slot P J), (theta i).checkVariance targetSigns (sourceSigns i) = true)
      (checked : a.checkVariance sourceSigns positive = true) :
      (a.bind theta).checkVariance targetSigns positive = true := by
    match a with
    | .recur args => rfl
    | .fixed a => exact Template.varianceBind a theta sourceSigns targetSigns positive substitutions checked
    | .tensor a b | .conj a b | .plus a b =>
      have parts := Bool.and_eq_true_iff.mp checked
      exact Bool.and_eq_true_iff.mpr (.intro
        (Definition.varianceBind a theta sourceSigns targetSigns positive substitutions parts.left)
        (Definition.varianceBind b theta sourceSigns targetSigns positive substitutions parts.right))
    | .lolli a b =>
      have parts := Bool.and_eq_true_iff.mp checked
      exact Bool.and_eq_true_iff.mpr (.intro
        (Template.varianceBind a theta sourceSigns targetSigns (!positive) substitutions parts.left)
        (Definition.varianceBind b theta sourceSigns targetSigns positive substitutions parts.right))
    | .bang a | .all s a | .ex s a | .nabla s allowed a =>
      exact Definition.varianceBind a theta sourceSigns targetSigns positive substitutions checked
end

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
