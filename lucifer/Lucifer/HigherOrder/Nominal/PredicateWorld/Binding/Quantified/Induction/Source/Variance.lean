import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Syntax
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Variance
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Expanded
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.VarianceSyntax

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
open Inductive.Kernel.Predicate (Slot Template Definition)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}
variable {G K : List (Ty S.arity)}

/-- Any captured formula is inactive with respect to the new local recursion. -/
theorem capturedVariance (a : Formula S N P G) (K : List (Ty S.arity)) (sign : Bool) :
    Variance (recursiveMask (K := K)) sign (a.rename (fun i => .there i)) :=
  (Family.Deep.unmarkedVariance a (fun _ => false) (fun _ => rfl) sign).rename
    (fun i => .there i) recursiveMask (fun _ => rfl)

theorem localPositive {K G} (b : Definition S N P K G) : Variance recursiveMask true (definition b) := by
  match b with
  | .recur args => exact .active _ _ rfl
  | .fixed a => exact capturedVariance (template a) K true
  | .tensor a b => exact .tensor (localPositive a) (localPositive b)
  | .lolli a b => exact .lolli (capturedVariance (template a) K false) (localPositive b)
  | .conj a b => exact .conj (localPositive a) (localPositive b)
  | .plus a b => exact .plus (localPositive a) (localPositive b)
  | .bang a => exact .bang (localPositive a)
  | .all s a => exact .all (localPositive a)
  | .ex s a => exact .ex (localPositive a)
  | .nabla s allowed a => exact .nabla allowed (localPositive a)
termination_by structural b

theorem operatorPositive (b : Definition S N P K K) : Positive (operator (G := G) b) :=
  (localPositive b).substitute (formalArguments K G)

mutual
  theorem templateVariance {G} (a : Template S N P G) (sign : Bool)
      (h : a.checkVariance (fun _ => true) sign = true) : Variance (fun _ => true) sign (template a) := by
    match a with
    | .hole i args =>
      have same : true = sign := by simpa only [Template.checkVariance, beq_iff_eq] using h
      subst sign
      exact .active _ _ rfl
    | .fixed a => exact Family.Deep.embedVariance _ _ _
    | .tensor a b => exact .tensor (templateVariance a sign (Bool.and_eq_true_iff.mp h).1) (templateVariance b sign (Bool.and_eq_true_iff.mp h).2)
    | .lolli a b => exact .lolli (templateVariance a (!sign) (Bool.and_eq_true_iff.mp h).1) (templateVariance b sign (Bool.and_eq_true_iff.mp h).2)
    | .conj a b => exact .conj (templateVariance a sign (Bool.and_eq_true_iff.mp h).1) (templateVariance b sign (Bool.and_eq_true_iff.mp h).2)
    | .plus a b => exact .plus (templateVariance a sign (Bool.and_eq_true_iff.mp h).1) (templateVariance b sign (Bool.and_eq_true_iff.mp h).2)
    | .bang a => exact .bang (templateVariance a sign h)
    | .all s a => exact .all (templateVariance a sign h)
    | .ex s a => exact .ex (templateVariance a sign h)
    | .nabla s allowed a => exact .nabla allowed (templateVariance a sign h)
    | .mu b args => exact ((definitionVariance b sign h).substitute (formalArguments _ G)).leastAt args
  termination_by structural a

  theorem definitionVariance {K G} (b : Definition S N P K G) (sign : Bool)
      (h : b.checkVariance (fun _ => true) sign = true) :
      Variance (extendMask K (fun _ => true)) sign (definition b) := by
    match b with
    | .recur args => exact .inactive _ _ rfl
    | .fixed a => exact (templateVariance a sign h).rename (fun i => .there i) _ (fun _ => rfl)
    | .tensor a b => exact .tensor (definitionVariance a sign (Bool.and_eq_true_iff.mp h).1) (definitionVariance b sign (Bool.and_eq_true_iff.mp h).2)
    | .lolli a b =>
      exact .lolli ((templateVariance a (!sign) (Bool.and_eq_true_iff.mp h).1).rename (fun i => .there i) _ (fun _ => rfl))
        (definitionVariance b sign (Bool.and_eq_true_iff.mp h).2)
    | .conj a b => exact .conj (definitionVariance a sign (Bool.and_eq_true_iff.mp h).1) (definitionVariance b sign (Bool.and_eq_true_iff.mp h).2)
    | .plus a b => exact .plus (definitionVariance a sign (Bool.and_eq_true_iff.mp h).1) (definitionVariance b sign (Bool.and_eq_true_iff.mp h).2)
    | .bang a => exact .bang (definitionVariance a sign h)
    | .all s a => exact .all (definitionVariance a sign h)
    | .ex s a => exact .ex (definitionVariance a sign h)
    | .nabla s allowed a => exact .nabla allowed (definitionVariance a sign h)
  termination_by structural b
end

/-- Predicate renaming cannot hide a compound legacy leaf. -/
theorem expandedRename {P Q G} {a : Formula S N P G} (ha : Family.Deep.Expanded a) (rho : Renaming P Q) :
    Family.Deep.Expanded (a.rename rho) := by
  induction a generalizing Q with
  | fixed a => exact ha
  | pred i args => trivial
  | tensor a b ia ib | lolli a b ia ib | conj a b ia ib | plus a b ia ib => exact .intro (ia ha.1 _) (ib ha.2 _)
  | bang a ia | all s a ia | ex s a ia | nabla s allowed a ia | allPred K a ia | exPred K a ia => exact ia ha _

mutual
  theorem templateExpanded {G} (a : Template S N P G) : Family.Deep.Expanded (template a) := by
    match a with
    | .hole i args => trivial
    | .fixed a => exact Family.Deep.embedExpanded _
    | .tensor a b | .lolli a b | .conj a b | .plus a b => exact .intro (templateExpanded a) (templateExpanded b)
    | .bang a | .all s a | .ex s a | .nabla s allowed a => exact templateExpanded a
    | .mu b args =>
      exact .intro (Family.Deep.expandedArguments _ _ (.intro ((definitionExpanded b).substitute _) trivial)) trivial
  termination_by structural a
  theorem definitionExpanded {K G} (b : Definition S N P K G) : Family.Deep.Expanded (definition b) := by
    match b with
    | .recur args => trivial
    | .fixed a => exact expandedRename (templateExpanded a) _
    | .tensor a b | .conj a b | .plus a b => exact .intro (definitionExpanded a) (definitionExpanded b)
    | .lolli a b => exact .intro (expandedRename (templateExpanded a) _) (definitionExpanded b)
    | .bang a | .all s a | .ex s a | .nabla s allowed a => exact definitionExpanded a
  termination_by structural b
end

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
