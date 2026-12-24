import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates.Proof

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
open Equational
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Formula replacement preserves one linear occurrence. Candidate variance
    reverses implication domains and handles local fixed points directly.
    The transitive dependency audit excludes every cut theorem. -/
theorem Template.mapProof {G} (a : Template S N P G) {rho eta : Assignment S N P}
    (related : a.Related rho eta) (w : World S N G) :
    CutFree w [a.instantiate rho] (a.instantiate eta) :=
  Candidates.transport a related w

theorem Definition.mapProof {K G} (b : Definition S N P K G) {rho eta : Assignment S N P}
    (related : b.Related rho eta) {p q : Formula S N K}
    (pq : CutFree (parameterWorld K) [p] q) (w : World S N G) :
    CutFree w [(b.instantiate rho).fill p] ((b.instantiate eta).fill q) :=
  Candidates.definitionTransport b related pq w

theorem Template.congruent {G} (a : Template S N P G) {rho eta : Assignment S N P}
    (eq : Equivalent rho eta) (w : World S N G) :
    CutFree w [a.instantiate rho] (a.instantiate eta) /\ CutFree w [a.instantiate eta] (a.instantiate rho) :=
  .intro (a.mapProof (a.relatedEquivalent eq) w) (a.mapProof (a.relatedEquivalent (.intro eq.right eq.left)) w)

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
