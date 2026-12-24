import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates.Application
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates.Variance
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Relation

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
open Kernel.Phase Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

mutual
  theorem relatedCandidates {G} (a : Template S N P G) {rho eta : Assignment S N P}
      (related : a.Related rho eta) : a.CandidateRelated (formulaValuation rho) (formulaValuation eta) := by
    match a with
    | .hole i args =>
      intro H w a g h
      exact proofIncluded related w a g h
    | .fixed a => trivial
    | .tensor a b | .conj a b | .plus a b => exact .intro (relatedCandidates a related.left) (relatedCandidates b related.right)
    | .lolli a b => exact .intro (relatedCandidates a related.left) (relatedCandidates b related.right)
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact relatedCandidates a related
    | .mu b args => exact relatedDefinitionCandidates b related
  theorem relatedDefinitionCandidates {K G} (a : Definition S N P K G) {rho eta : Assignment S N P}
      (related : a.Related rho eta) : a.CandidateRelated (formulaValuation rho) (formulaValuation eta) := by
    match a with
    | .recur args => trivial
    | .fixed a => exact relatedCandidates a related
    | .tensor a b | .conj a b | .plus a b => exact .intro (relatedDefinitionCandidates a related.left) (relatedDefinitionCandidates b related.right)
    | .lolli a b => exact .intro (relatedCandidates a related.left) (relatedDefinitionCandidates b related.right)
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => exact relatedDefinitionCandidates a related
end

/-- General template transport, including nested mu and negative parameter
    occurrences, reconstructed from candidates without a cut theorem. -/
theorem transport {G} (a : Template S N P G) {rho eta : Assignment S N P}
    (related : a.Related rho eta) (w : World S N G) :
    CutFree w [a.instantiate rho] (a.instantiate eta) := by
  have source := representation a (formulaRepresents rho)
  have target := representation a (formulaRepresents eta)
  have result := target.reflects w (identitySubstitution G) _
    (map a (relatedCandidates a related) w _ _ (source.identity w (identitySubstitution G)))
  simpa only [Phase.proof, substituteFormulaIdentity] using result

theorem definitionTransport {K G} (b : Definition S N P K G) {rho eta : Assignment S N P}
    (related : b.Related rho eta) {mode : Mode} {p q : Formula S N K}
    (pq : Derives mode (parameterWorld K) [p] q) (w : World S N G) :
    CutFree w [(b.instantiate rho).fill p] ((b.instantiate eta).fill q) := by
  have source := definitionRepresentation b (formulaRepresents rho) (formulaCandidate p)
  have target := definitionRepresentation b (formulaRepresents eta) (formulaCandidate q)
  have result := target.reflects w (identitySubstitution G) _
    (definitionMap b (relatedDefinitionCandidates b related) (proofIncluded pq) w _ _
      (source.identity w (identitySubstitution G)))
  simpa only [Phase.proof, substituteFormulaIdentity] using result

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
