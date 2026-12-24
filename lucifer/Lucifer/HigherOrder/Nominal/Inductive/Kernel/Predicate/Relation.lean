import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Binding
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Transport

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

def UniformLe (rho eta : Assignment S N P) : Prop :=
  forall {K} (i : Slot P K), CutFree (parameterWorld K) [rho i] (eta i)

def Equivalent (rho eta : Assignment S N P) : Prop := UniformLe rho eta /\ UniformLe eta rho

/- The hypotheses record exactly the proof directions needed at each
   occurrence. Negative positions reverse the assignments. -/
mutual
  def Template.Related (rho eta : Assignment S N P) {G} (a : Template S N P G) : Prop :=
    match a with
    | .hole i _ => CutFree (parameterWorld _) [rho i] (eta i)
    | .fixed _ => True
    | .tensor a b | .conj a b | .plus a b => a.Related rho eta /\ b.Related rho eta
    | .lolli a b => a.Related eta rho /\ b.Related rho eta
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => a.Related rho eta
    | .mu b _ => b.Related rho eta
  def Definition.Related (rho eta : Assignment S N P) {K G} (a : Definition S N P K G) : Prop :=
    match a with
    | .recur _ => True
    | .fixed a => a.Related rho eta
    | .tensor a b | .conj a b | .plus a b => a.Related rho eta /\ b.Related rho eta
    | .lolli a b => a.Related eta rho /\ b.Related rho eta
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => a.Related rho eta
end

mutual
  theorem Template.relatedEquivalent {G} (a : Template S N P G) {rho eta : Assignment S N P}
      (h : Equivalent rho eta) : a.Related rho eta := by
    match a with
    | .hole i args => exact h.left i
    | .fixed a => trivial
    | .tensor a b | .conj a b | .plus a b => exact .intro (Template.relatedEquivalent a h) (Template.relatedEquivalent b h)
    | .lolli a b => exact .intro (Template.relatedEquivalent a (.intro h.right h.left)) (Template.relatedEquivalent b h)
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact Template.relatedEquivalent a h
    | .mu b args => exact Definition.relatedEquivalent b h
  theorem Definition.relatedEquivalent {K G} (a : Definition S N P K G) {rho eta : Assignment S N P}
      (h : Equivalent rho eta) : a.Related rho eta := by
    match a with
    | .recur args => trivial
    | .fixed a => exact Template.relatedEquivalent a h
    | .tensor a b | .conj a b | .plus a b => exact .intro (Definition.relatedEquivalent a h) (Definition.relatedEquivalent b h)
    | .lolli a b => exact .intro (Template.relatedEquivalent a (.intro h.right h.left)) (Definition.relatedEquivalent b h)
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact Definition.relatedEquivalent a h
end

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
