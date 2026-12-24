import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Syntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering
open Kernel.Predicate (Slot)
open Quantified (liftSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

theorem closedSubstitution {G H} (a : Kernel.Predicate.Template S N P G) (sigma : Substitution S G H) :
    closed (a.substitute sigma) = closed a := by
  match a with
  | .hole _ _ | .fixed _ | .mu _ _ => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [Kernel.Predicate.Template.substitute, closed, closedSubstitution a sigma, closedSubstitution b sigma]
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a =>
    simp only [Kernel.Predicate.Template.substitute, closed, closedSubstitution a]
termination_by structural a

theorem acceptedSubstitution {G H} (a : Kernel.Predicate.Template S N P G) (sigma : Substitution S G H) :
    accepted (a.substitute sigma) = accepted a := by
  match a with
  | .hole _ _ | .fixed _ | .mu _ _ => rfl
  | .tensor a b | .conj a b | .plus a b =>
    simp only [Kernel.Predicate.Template.substitute, accepted, acceptedSubstitution a sigma, acceptedSubstitution b sigma]
  | .lolli a b => simp only [Kernel.Predicate.Template.substitute, accepted, closedSubstitution, acceptedSubstitution b sigma]
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a => simp only [Kernel.Predicate.Template.substitute, accepted, acceptedSubstitution a]
termination_by structural a

theorem closedFormulaSubstitution {G H} (a : Kernel.Predicate.Template S N P G) (sigma : Substitution S G H) :
    closedFormula (a.substitute sigma) = substituteFormula sigma (closedFormula a) := Template.instantiateSubstitution a _ sigma

theorem lowerSubstitution {G H} (a : Kernel.Predicate.Template S N P G) (h : accepted a = true)
    (sigma : Substitution S G H) :
    lower (a.substitute sigma) ((acceptedSubstitution a sigma).trans h) = (lower a h).substitute sigma := by
  match a with
  | .hole _ _ => rfl
  | .fixed a => exact congrArg Body.fixed (Single.embedSubstitution a sigma)
  | .tensor a b | .conj a b | .plus a b =>
    simp only [Kernel.Predicate.Template.substitute, lower, Body.substitute,
      lowerSubstitution a (Bool.and_eq_true_iff.mp h).1 sigma, lowerSubstitution b (Bool.and_eq_true_iff.mp h).2 sigma]
  | .lolli a b => simp only [Kernel.Predicate.Template.substitute, lower, Body.substitute,
      closedFormulaSubstitution, lowerSubstitution b (Bool.and_eq_true_iff.mp h).2 sigma]
  | .bang a | .all _ a | .ex _ a | .nabla _ _ a =>
    simp only [Kernel.Predicate.Template.substitute, lower, Body.substitute, lowerSubstitution a h]
  | .mu b args => exact congrArg Body.fixed (closedFormulaSubstitution (.mu b args) sigma)
termination_by structural a

theorem compileSubstitution {G H} (a : Kernel.Predicate.Template S N P G) (sigma : Substitution S G H) :
    compile (a.substitute sigma) = (compile a).map (Body.substitute sigma) := by
  unfold compile
  split
  . rename_i h
    have ha := (acceptedSubstitution a sigma).symm.trans h
    rw [dite_eq_left ha]
    exact congrArg some (lowerSubstitution a ha sigma)
  . rename_i h
    have ha : Not (accepted a = true) := fun ha => h ((acceptedSubstitution a sigma).trans ha)
    rw [dite_eq_right ha]
    rfl

mutual
  theorem closedBind {G} (a : Kernel.Predicate.Template S N P G) (h : closed a = true)
      (theta : Kernel.Predicate.Replacement S N P P) : a.bind theta = a := by
    match a with
    | .hole _ _ => cases h
    | .fixed _ => rfl
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [Kernel.Predicate.Template.bind, closedBind a (Bool.and_eq_true_iff.mp h).1 theta,
        closedBind b (Bool.and_eq_true_iff.mp h).2 theta]
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => simp only [Kernel.Predicate.Template.bind, closedBind a h theta]
    | .mu b args => simp only [Kernel.Predicate.Template.bind, bodyClosedBind b h theta]
  theorem bodyClosedBind {K G} (b : Kernel.Predicate.Definition S N P K G) (h : bodyClosed b = true)
      (theta : Kernel.Predicate.Replacement S N P P) : b.bind theta = b := by
    match b with
    | .recur _ => rfl
    | .fixed a => simp only [Kernel.Predicate.Definition.bind, closedBind a h theta]
    | .tensor a b | .conj a b | .plus a b =>
      simp only [Kernel.Predicate.Definition.bind, bodyClosedBind a (Bool.and_eq_true_iff.mp h).1 theta,
        bodyClosedBind b (Bool.and_eq_true_iff.mp h).2 theta]
    | .lolli a b => simp only [Kernel.Predicate.Definition.bind, closedBind a (Bool.and_eq_true_iff.mp h).1 theta,
        bodyClosedBind b (Bool.and_eq_true_iff.mp h).2 theta]
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => simp only [Kernel.Predicate.Definition.bind, bodyClosedBind a h theta]
end

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering
