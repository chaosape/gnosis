import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates.Interpretation

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
open Kernel.Phase
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

mutual
  /-- Candidate preservation for arbitrary predicate occurrences, including
      negative positions and parameterized local fixed points. -/
  theorem representation {G} (a : Template S N P G) {rho : Assignment S N P} {v : Valuation S N P}
      (h : Represents rho v) : EqualityCandidate (a.instantiate rho) (interpret v a) := by
    match a with
    | .hole i args => exact (h i).reindex args
    | .fixed a => exact formulaCandidate a
    | .tensor a b => exact (representation a h).tensor (representation b h)
    | .lolli a b => exact (representation a h).lolli (representation b h)
    | .conj a b => exact (representation a h).conj (representation b h)
    | .plus a b => exact (representation a h).plus (representation b h)
    | .bang a => exact (representation a h).bang
    | .all _ a => exact (representation a h).all
    | .ex _ a => exact (representation a h).ex
    | .nabla _ allowed a => exact (representation a h).nabla allowed
    | .mu b args => exact (muCandidate (b.instantiate rho) (interpretDefinition v b)
        (recursiveMonotone v b) (fun hx => definitionRepresentation b h hx)).reindex args
  theorem definitionRepresentation {K G} (b : Definition S N P K G) {rho : Assignment S N P} {v : Valuation S N P}
      (h : Represents rho v) {i : Formula S N K} {x : Phase.Predicate S N K}
      (hx : EqualityCandidate i x) : EqualityCandidate ((b.instantiate rho).fill i) (interpretDefinition v b x) := by
    match b with
    | .recur args => exact hx.reindex args
    | .fixed a => exact representation a h
    | .tensor a b => exact (definitionRepresentation a h hx).tensor (definitionRepresentation b h hx)
    | .lolli a b => exact (representation a h).lolli (definitionRepresentation b h hx)
    | .conj a b => exact (definitionRepresentation a h hx).conj (definitionRepresentation b h hx)
    | .plus a b => exact (definitionRepresentation a h hx).plus (definitionRepresentation b h hx)
    | .bang a => exact (definitionRepresentation a h hx).bang
    | .all _ a => exact (definitionRepresentation a h hx).all
    | .ex _ a => exact (definitionRepresentation a h hx).ex
    | .nabla _ allowed a => exact (definitionRepresentation a h hx).nabla allowed
end

def formulaValuation (rho : Assignment S N P) : Valuation S N P := fun i => interpretFormula (rho i)

theorem formulaRepresents (rho : Assignment S N P) : Represents rho (formulaValuation rho) := fun i => formulaCandidate (rho i)

theorem natural {G} (a : Template S N P G) {rho : Assignment S N P} {v : Valuation S N P}
    (h : Represents rho v) : Natural (interpret v a) := (representation a h).natural

theorem closed {G} (a : Template S N P G) {rho : Assignment S N P} {v : Valuation S N P}
    (h : Represents rho v) : Closed (interpret v a) := (representation a h).closed

theorem respectful {G} (a : Template S N P G) {rho : Assignment S N P} {v : Valuation S N P}
    (h : Represents rho v) : Respectful (interpret v a) := (representation a h).respectful

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
