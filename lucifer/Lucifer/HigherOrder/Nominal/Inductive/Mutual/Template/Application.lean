import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template.Variance
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.Application

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template
open Equational
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

mutual
  theorem relatedEquivalent {G} (a : Kernel.Predicate.Template S N P G) {rho eta : Assignment S N P}
      (forward : Nested.Entails rho eta) (backward : Nested.Entails eta rho) : Related a rho eta := by
    match a with
    | .hole i _ => exact forward i
    | .fixed _ => trivial
    | .tensor a b | .conj a b | .plus a b =>
      exact .intro (relatedEquivalent a forward backward) (relatedEquivalent b forward backward)
    | .lolli a b => exact .intro (relatedEquivalent a backward forward) (relatedEquivalent b forward backward)
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact relatedEquivalent a forward backward
    | .mu b _ => exact bodyRelatedEquivalent b forward backward
  theorem bodyRelatedEquivalent {K G} (b : Kernel.Predicate.Definition S N P K G) {rho eta : Assignment S N P}
      (forward : Nested.Entails rho eta) (backward : Nested.Entails eta rho) : BodyRelated b rho eta := by
    match b with
    | .recur _ => trivial
    | .fixed a => exact relatedEquivalent a forward backward
    | .tensor a b | .conj a b | .plus a b =>
      exact .intro (bodyRelatedEquivalent a forward backward) (bodyRelatedEquivalent b forward backward)
    | .lolli a b => exact .intro (relatedEquivalent a backward forward) (bodyRelatedEquivalent b forward backward)
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact bodyRelatedEquivalent a forward backward
end

theorem congruent {G} (a : Kernel.Predicate.Template S N P G) {rho eta : Assignment S N P}
    (forward : Nested.Entails rho eta) (backward : Nested.Entails eta rho) (w : World S N G) :
    CutFree w [instantiate rho a] (instantiate eta a) /\ CutFree w [instantiate eta a] (instantiate rho a) :=
  .intro (mapProof a (relatedEquivalent a forward backward) w)
    (mapProof a (relatedEquivalent a backward forward) w)

/-- An accepted parameter change is usable between arbitrary producers and
    clients, with cut-free output and the exact combined linear context. -/
theorem applyTemplate {G m n} (a : Kernel.Predicate.Template S N P G) {rho eta : Assignment S N P}
    (related : Related a rho eta) {w : World S N G} {gamma delta c}
    (producer : Derives m w gamma (instantiate rho a))
    (client : Derives n w (instantiate eta a :: delta) c) : CutFree w (gamma ++ delta) c := by
  have conversion := mapProof a related w
  have value : CutFree w gamma (instantiate eta a) := by
    simpa only [List.append_nil] using cutAdmissible (d := []) (Nested.normalize producer) conversion
  exact cutAdmissible value (Nested.normalize client)

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template
