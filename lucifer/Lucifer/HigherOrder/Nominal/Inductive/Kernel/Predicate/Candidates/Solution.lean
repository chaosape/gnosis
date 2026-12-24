import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates.Invariant

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
open Kernel.Phase Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

/-- Every proposed representing formula must supply its own identity resource
    to the intersection. An upper invariant alone does not establish this. -/
def Generates (F : Family.System S N P) (rho : Assignment S N P) : Prop :=
  forall {K G} (i : Slot P K) (w : World S N G) (args : Substitution S K G),
    Families.least (operator F) i w args [substituteFormula args (rho i)]

theorem representedSolution {mode : Mode} (F : Family.System S N P) (rho : Assignment S N P)
    (proofs : Family.Obligations mode F rho) (generates : Generates F rho) :
    Represents rho (Families.least (operator F)) := fun i => {
  natural := Families.natural _ i
  closed := Families.closed _ i
  respectful := Families.respectful _ i
  identity := generates i
  reflects := reflectsInvariant F rho proofs i }

/-- Representation itself forces kernel-checkable, cut-free obligations. -/
theorem solutionObligations (F : Family.System S N P) (rho : Assignment S N P)
    (represented : Represents rho (Families.least (operator F))) : Family.Obligations .free F rho := by
  intro K i
  have identity := (operatorRepresents F represented i).identity (parameterWorld K) (identitySubstitution K)
  have folded := Families.fold _ (operatorMonotone F) i (parameterWorld K) (identitySubstitution K) _ identity
  have result := (represented i).reflects (parameterWorld K) (identitySubstitution K) _ folded
  simpa only [Phase.proof, unfoldAssignment, substituteFormulaIdentity] using result

/-- This is a characterization of the remaining representation obligation,
    not an assumption that every simultaneous system has such a solution. -/
theorem representedSolutionIff (F : Family.System S N P) (rho : Assignment S N P) :
    Represents rho (Families.least (operator F)) <-> Family.Obligations .free F rho /\ Generates F rho :=
  .intro (fun h => .intro (solutionObligations F rho h) (fun i => (h i).identity))
    (fun h => representedSolution F rho h.left h.right)

theorem solutionUnfold {mode : Mode} (F : Family.System S N P) (rho : Assignment S N P)
    (proofs : Family.Obligations mode F rho) (generates : Generates F rho) :
    Families.Below (Families.least (operator F)) (operator F (Families.least (operator F))) :=
  Families.unfoldOfRepresented _ (operatorMonotone F)
    (operatorEligible F (.intro rho (representedSolution F rho proofs generates)))

/-- The bottom candidate is below every closed coordinate. This uses
    continuation closure, not a claim that the bottom predicate is empty. -/
theorem bottomBelow (f : Valuation S N P -> Valuation S N P) {K} (i : Slot P K) :
    Phase.Included Phase.bottom (Families.least f i) :=
  closeLeast (Families.closed f i) (fun _ _ _ h => False.elim h)

def zeroAssignment : Assignment S N P := fun _ => Formula.zero

theorem zeroGenerates (F : Family.System S N P) : Generates F zeroAssignment :=
  fun i w args => bottomBelow (operator F) i w args _ (bottomCandidate.identity w args)

/-- A zero invariant is a genuine candidate solution whenever its obligations
    hold; no inhabitation or finite-unfolding assumption is needed. -/
theorem zeroSolution {mode : Mode} (F : Family.System S N P)
    (proofs : Family.Obligations mode F zeroAssignment) :
    Represents zeroAssignment (Families.least (operator F)) :=
  representedSolution F zeroAssignment proofs (zeroGenerates F)

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
