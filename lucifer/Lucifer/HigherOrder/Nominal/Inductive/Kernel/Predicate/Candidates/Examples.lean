import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates.Proof
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates.Solution
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Family.Examples

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
open Kernel.Phase Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)}

/-- Both coordinates of A = a + B, B = A have exactly the candidate for a.
    The lower bound uses fold; it does not presume general family unfolding. -/
theorem seedLower (a : Formula S N K) :
    Families.Below (formulaValuation (Family.seedAssignment a)) (Families.least (operator (Family.seedCycle a))) := by
  have first : Phase.Included (interpretFormula a) (Families.least (operator (Family.seedCycle a)) .here) := by
    intro H w args g input
    apply Families.fold _ (operatorMonotone (Family.seedCycle a)) .here w args g
    change plus (interpretFormula a)
      (reindex (identitySubstitution K) (Families.least (operator (Family.seedCycle a)) (.there .here))) w args g
    exact enter (unionNatural (formulaCandidate a).natural
      (reindexNatural _ (Families.natural _ _))) w args g (Or.inl input)
  intro J i H w args g input
  cases i with
  | here => exact first w args g input
  | there i => cases i with
    | here =>
      apply Families.fold _ (operatorMonotone (Family.seedCycle a)) (.there .here) w args g
      exact first w args g input
    | there j => nomatch j

theorem seedExact (a : Formula S N K) :
    @Eq (Valuation S N [K,K]) (Families.least (operator (Family.seedCycle a))) (formulaValuation (Family.seedAssignment a)) :=
  Families.belowAntisymm (invariant _ _ (Family.seedObligations a)) (seedLower a)

theorem seedRepresents (a : Formula S N K) :
    Represents (Family.seedAssignment a) (Families.least (operator (Family.seedCycle a))) := by
  rw [seedExact]
  exact formulaRepresents _

/-- In this concrete system the general unfolding hypothesis is discharged. -/
theorem seedUnfold (a : Formula S N K) :
    Families.Below (Families.least (operator (Family.seedCycle a)))
      (operator (Family.seedCycle a) (Families.least (operator (Family.seedCycle a)))) :=
  Families.unfoldOfRepresented _ (operatorMonotone _) (operatorEligible _ (.intro _ (seedRepresents a)))

theorem seedIdentity (a : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    Families.least (operator (Family.seedCycle a)) .here w args [substituteFormula args a] :=
  (seedRepresents a .here).identity w args

/-- The second coordinate can be consumed with two distinct occurrences of
    the residual resource; the output context retains both occurrences. -/
theorem seedUseTwice (a b : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args a, substituteFormula args b, substituteFormula args b]
      (.tensor (substituteFormula args a) (.tensor (substituteFormula args b) (substituteFormula args b))) := by
  have member := (seedRepresents a (.there .here)).identity w args
  have client : CutFree (parameterWorld K) [a,b,b] (.tensor a (.tensor b b)) :=
    .tensorR .id (.tensorR .id .id)
  exact useInvariant _ _ (Family.seedObligations a) (.there .here) w args _ member client

/-- The continuation can contain a real cut. Candidate soundness consumes it
    directly, rather than using the already-established cut theorem. -/
theorem seedUseWithCut (a b : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args a, substituteFormula args b]
      (.tensor (substituteFormula args a) (substituteFormula args b)) := by
  have client : Provable (parameterWorld K) [a,b] (.tensor a b) :=
    .cut rfl (.id : Provable (parameterWorld K) [a] a) (.tensorR .id .id)
  exact useInvariant _ _ (Family.seedObligations a) .here w args _ (seedIdentity a w args) client

/-- Obligation proofs containing cut are accepted without normalizing them
    with a cut theorem first. -/
theorem seedObligationsWithCut (a : Formula S N K) :
    Family.Obligations .full (Family.seedCycle a) (Family.seedAssignment a) := by
  intro J i
  have p := (Family.seedObligations a i).ofCutFree .full
  simpa only [List.append_nil] using (Derives.cut rfl p (.id : Provable (parameterWorld J) [Family.seedAssignment a i] (Family.seedAssignment a i)))

theorem seedReflectWithCut (a : Formula S N K) (w : World S N G) (args : Substitution S K G)
    (g : Context S N G) (h : Families.least (operator (Family.seedCycle a)) .here w args g) :
    CutFree w g (substituteFormula args a) :=
  reflectsInvariant _ _ (seedObligationsWithCut a) .here w args g h

/-- Candidate reflection preserves the independent resource countermodels. -/
theorem noCandidateDiscard (hist : Scoped.History S N G) : Not
    (Families.least (operator (Family.seedCycle (Formula.one : Formula S N G))) .here
      (World.base hist) (identitySubstitution G) [token]) := by
  intro h
  have p := reflectsInvariant _ _ (Family.seedObligations (.one : Formula S N G)) .here _ _ _ h
  exact noDiscard hist (p.ofCutFree .full)

theorem noCandidateDuplication (hist : Scoped.History S N G) : Not
    (Families.least (operator (Family.seedCycle (Formula.tensor token token : Formula S N G))) .here
      (World.base hist) (identitySubstitution G) [token]) := by
  intro h
  have p := reflectsInvariant _ _ (Family.seedObligations (.tensor token token : Formula S N G)) .here _ _ _ h
  apply noDuplication hist
  simpa only [Family.seedAssignment, substituteFormulaIdentity] using p.ofCutFree .full

/-- X = mu Y. (X + Y) has zero as a checked simultaneous invariant. -/
theorem nestedZeroObligations :
    Family.Obligations .free (Family.nested : Family.System S N [K]) zeroAssignment := by
  intro J i
  cases i with
  | here =>
    have p := seedInduction (parameterWorld K) (Formula.zero : Formula S N K) (identitySubstitution K)
    simpa only [Family.nested, zeroAssignment, Template.instantiate, Definition.instantiate,
      substituteFormulaIdentity] using p
  | there j => nomatch j

theorem nestedRepresents : Represents (zeroAssignment : Assignment S N [K])
    (Families.least (operator Family.nested)) := zeroSolution _ nestedZeroObligations

theorem nestedUnfold : Families.Below
    (Families.least (operator (Family.nested : Family.System S N [K])))
    (operator Family.nested (Families.least (operator Family.nested))) :=
  solutionUnfold _ zeroAssignment nestedZeroObligations (zeroGenerates _)

/-- No empty-context realizer can be manufactured by the dependent nested
    cycle. Reflection would give a proof of zero in an inhabited base world. -/
theorem nestedNotEmpty (hist : Scoped.History S N G) (args : Substitution S K G) : Not
    (Families.least (operator (Family.nested : Family.System S N [K])) .here (World.base hist) args []) := by
  intro h
  exact consistency hist ((nestedRepresents .here).reflects _ _ _ h |>.ofCutFree .full)

/-- A valid upper invariant need not generate the least family. In particular,
    one is an invariant of A = zero + B, B = A, but cannot represent it. -/
theorem upperInvariantInsufficient :
    Family.Obligations .free (Family.seedCycle (Formula.zero : Formula S N K)) (Family.seedAssignment .one) /\
      Not (Generates (Family.seedCycle (Formula.zero : Formula S N K)) (Family.seedAssignment .one)) := by
  constructor
  . intro J i
    cases i with
    | here =>
      have p : CutFree (parameterWorld (S := S) (N := N) K) [.plus .zero .one] .one := .plusL .zeroL .id
      simpa only [Family.seedCycle, Family.seedAssignment, Template.instantiate, substituteFormulaIdentity] using p
    | there i => cases i with
      | here =>
        simpa only [Family.seedCycle, Family.seedAssignment, Template.instantiate, substituteFormulaIdentity] using
          (Derives.id : CutFree (parameterWorld (S := S) (N := N) K) [.one] .one)
      | there j => nomatch j
  . intro gen
    have member := gen .here (parameterWorld (S := S) (N := N) K) (identitySubstitution K)
    have p := reflectsInvariant _ _ (Family.seedObligations (.zero : Formula S N K)) .here _ _ _ member
    have p' : Provable (parameterWorld (S := S) (N := N) K) [.one] .zero := by
      simpa only [Family.seedAssignment, substituteFormulaIdentity] using p.ofCutFree .full
    exact consistency (parameterHistory K) (.cut rfl .oneR p')

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
