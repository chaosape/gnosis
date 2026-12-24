import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction.Comparison
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction.Semantics
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedExamples

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction
open Kernel.Predicate (Slot)
open Nested
open Equational
open Quantified (identitySubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)}

/-- X = seed + Z ** Y; Y = mu Y. X; Z = mu Z. one + Z.
    Two distinct local definitions of the same arity occur below tensor. -/
def paired (a : Kernel.Formula S N K) : Specification S N [K] [K,K] where
  context := fun i => match i with
    | .here => .plus (.fixed a) (.tensor (.hole (.there (.there .here)) (identitySubstitution K))
        (.hole (.there .here) (identitySubstitution K)))
    | .there j => nomatch j
  localBody := fun j => match j with
    | .here => .fixed (.hole .here (identitySubstitution K))
    | .there .here => .plus (.fixed (.fixed .one)) (.recur (identitySubstitution K))
    | .there (.there j) => nomatch j

theorem pairedAccepted (a : Kernel.Formula S N K) : check (paired a) = true := rfl

def pairedResult (a : Kernel.Formula S N K) : Formula S N K := result (paired a) (pairedAccepted a) .here

theorem pairedBuild (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (Single.embed a)] (substituteFormula args (pairedResult a)) := .muR (.plusR1 .id)

theorem capturedEliminate (a : Formula S N K) :
    CutFree (parameterWorld K) [Template.instantiate (Single.singleAssignment a)
      (.mu (.fixed (.hole (.here : Slot [K] K) (identitySubstitution K))) (identitySubstitution K))] a := by
  refine Derives.muL (I := Single.singleAssignment a) ?_ (fun _ => .refl _) ?_
  . intro J i
    cases i with
    | here =>
      change CutFree (parameterWorld K) [substituteFormula (identitySubstitution K) a] a
      rw [substituteFormulaIdentity]
      exact .id
    | there i => nomatch i
  . change CutFree (parameterWorld K) [substituteFormula (identitySubstitution K) a] a
    rw [substituteFormulaIdentity]
    exact .id

theorem unitCycleEliminate (a : Formula S N K) :
    CutFree (parameterWorld K) [Template.instantiate (Single.singleAssignment a)
      (.mu (.plus (.fixed (.fixed .one)) (.recur (identitySubstitution K))) (identitySubstitution K))] .one := by
  refine Derives.muL (I := Single.singleAssignment .one) ?_ (fun _ => .refl _) .id
  intro J i
  cases i with
  | here => exact .plusL .id .id
  | there i => nomatch i

/-- The complete source obligation uses both local binders. The local unit
    is eliminated explicitly; the captured linear invariant is used once. -/
theorem pairedStep (a : Kernel.Formula S N K) :
    CutFree (parameterWorld K)
      [Template.instantiate (Single.singleAssignment (Single.embed a))
        ((source (paired a) (pairedAccepted a)).body .here)] (Single.embed a) := by
  rw [sourceFill]
  apply Derives.plusL Derives.id
  have map := Derives.tensorL (Derives.tensorR (unitCycleEliminate (Single.embed a)) (capturedEliminate (Single.embed a)))
  exact compose map (.tensorL (.oneL .id))

theorem pairedEliminate (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (pairedResult a)] (substituteFormula args (Single.embed a)) := by
  have steps : forall {J} (i : Slot [K] J), CutFree (parameterWorld J)
      [Template.instantiate (Single.singleAssignment (Single.embed a)) ((source (paired a) (pairedAccepted a)).body i)]
      (Single.singleAssignment (Single.embed a) i) := by
    intro J i
    cases i with
    | here => exact pairedStep a
    | there i => nomatch i
  exact instantiateProof (sourceInduction (paired a) (pairedAccepted a) _ steps .here) w args

theorem pairedUse (a : Kernel.Formula S N K) (c : Formula S N K) :
    CutFree (parameterWorld K) [pairedResult a, c, c] (.tensor (Single.embed a) (.tensor c c)) := by
  have h := pairedEliminate a (parameterWorld K) (identitySubstitution K)
  simp only [substituteFormulaIdentity] at h
  exact .tensorR h (.tensorR .id .id)

theorem pairedNoDiscard (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [pairedResult Kernel.token] .one) := by
  intro bad
  have p := pairedBuild (Kernel.token : Kernel.Formula S N G) (World.base hist) (identitySubstitution G)
  simp only [substituteFormulaIdentity] at p
  exact noDiscard hist (.cut rfl (p.ofCutFree .full) bad)

theorem pairedNoDuplication (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [pairedResult Kernel.token]
      (.tensor (pairedResult Kernel.token) (pairedResult Kernel.token))) := by
  intro bad
  have p := pairedBuild (Kernel.token : Kernel.Formula S N G) (World.base hist) (identitySubstitution G)
  have q := pairedEliminate (Kernel.token : Kernel.Formula S N G) (World.base hist) (identitySubstitution G)
  simp only [substituteFormulaIdentity] at p q
  exact noDuplication hist (.cut rfl (p.ofCutFree .full)
    (.cut rfl bad (.tensorL (.tensorR (q.ofCutFree .full) (q.ofCutFree .full)))))

/-- A unary local binder occurs under an existential in a nullary equation.
    It captures the outer predicate but has its own unary recursive call. -/
def heterogeneous (t : Ty S.arity) (a : Kernel.Formula S N []) : Specification S N [[]] [[t]] where
  context := fun i => match i with
    | .here => .plus (.fixed a) (.ex t (.hole (.there .here) (identitySubstitution [t])))
    | .there j => nomatch j
  localBody := fun i => match i with
    | .here => .plus (.fixed (.hole .here (fun v => nomatch v))) (.recur (identitySubstitution [t]))
    | .there j => nomatch j

theorem heterogeneousAccepted (t : Ty S.arity) (a : Kernel.Formula S N []) : check (heterogeneous t a) = true := rfl

theorem heterogeneousBuild (t : Ty S.arity) (a : Kernel.Formula S N []) (w : World S N G) (args : Substitution S [] G) :
    CutFree w [substituteFormula args (Single.embed a)]
      (substituteFormula args (result (heterogeneous t a) (heterogeneousAccepted t a) .here)) := .muR (.plusR1 .id)

/-- A nominal binder in the context uses the existing shared-world rules. -/
def generic (t : Ty S.arity) (allowed : List.Mem t N) : Specification S N [[]] [[t]] where
  context := fun i => match i with
    | .here => .nabla t allowed (.hole (.there .here) (identitySubstitution [t]))
    | .there j => nomatch j
  localBody := (heterogeneous t (.one : Kernel.Formula S N [])).localBody

theorem genericAccepted (t : Ty S.arity) (allowed : List.Mem t N) : check (generic t allowed) = true := rfl

/-- Even an unused local declaration is checked. An unsupported tail cannot
    be hidden by selecting only the first local or outer component. -/
def rejectedLocal : Specification S N [K] [K,K] where
  context := fun i => match i with | .here => .fixed .one | .there j => nomatch j
  localBody := fun i => match i with
    | .here => .fixed (.fixed .one)
    | .there .here => .fixed doubleNegative
    | .there (.there j) => nomatch j

theorem rejectedLocalCheck : check (rejectedLocal : Specification S N [K] [K,K]) = false := rfl

theorem rejectedLocalCompile : compile (rejectedLocal : Specification S N [K] [K,K]) = none := rfl

def rejectedContext : Specification S N [K] [] where
  context := fun i => match i with | .here => doubleNegative | .there j => nomatch j
  localBody := fun j => nomatch j

theorem rejectedContextCompile : compile (rejectedContext : Specification S N [K] []) = none := rfl

def empty : Specification S N [] [] where
  context := fun i => nomatch i
  localBody := fun i => nomatch i

theorem emptyAccepted : check (empty : Specification S N [] []) = true := rfl

/-- Multiple outer equations and same-arity local binders retain their
    identities through both the left and right signature injections. -/
def mutualPair (a : Kernel.Formula S N K) : Specification S N [K,K] [K,K] where
  context := fun i => match i with
    | .here => .plus (.fixed a) (.hole (.there (.there .here)) (identitySubstitution K))
    | .there .here => .tensor (.fixed .one) (.hole (.there (.there (.there .here))) (identitySubstitution K))
    | .there (.there j) => nomatch j
  localBody := fun i => match i with
    | .here => .fixed (.hole (.there .here) (identitySubstitution K))
    | .there .here => .fixed (.hole .here (identitySubstitution K))
    | .there (.there j) => nomatch j

theorem mutualPairAccepted (a : Kernel.Formula S N K) : check (mutualPair a) = true := rfl

theorem mutualPairBuild (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (Single.embed a)]
      (substituteFormula args (result (mutualPair a) (mutualPairAccepted a) (.there .here))) :=
  .muR (.tensorR .oneR (.muR (.muR (.plusR1 .id))))

theorem referenceEliminate {P} (rho : Assignment S N P) (i : Slot P K) :
    CutFree (parameterWorld K) [Template.instantiate rho
      (.mu (.fixed (.hole i (identitySubstitution K))) (identitySubstitution K))] (rho i) := by
  refine Derives.muL (I := Single.singleAssignment (rho i)) ?_ (fun _ => .refl _) ?_
  . intro J j
    cases j with
    | here =>
      change CutFree (parameterWorld K) [substituteFormula (identitySubstitution K) (rho i)] (rho i)
      rw [substituteFormulaIdentity]
      exact .id
    | there j => nomatch j
  . change CutFree (parameterWorld K) [substituteFormula (identitySubstitution K) (rho i)] (rho i)
    rw [substituteFormulaIdentity]
    exact .id

theorem mutualPairSteps (a : Kernel.Formula S N K) {J} (i : Slot [K,K] J) :
    CutFree (parameterWorld J)
      [Template.instantiate (seedInvariant (Single.embed a)) ((source (mutualPair a) (mutualPairAccepted a)).body i)]
      (seedInvariant (Single.embed a) i) := by
  cases i with
  | here =>
    rw [sourceFill]
    exact .plusL .id (referenceEliminate (seedInvariant (Single.embed a)) (.there .here))
  | there i => cases i with
    | here =>
      rw [sourceFill]
      exact .tensorL (.oneL (referenceEliminate (seedInvariant (Single.embed a)) .here))
    | there j => nomatch j

theorem mutualPairEliminate (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G)
    (i : Slot [K,K] K) : CutFree w
      [substituteFormula args (result (mutualPair a) (mutualPairAccepted a) i)]
      (substituteFormula args (Single.embed a)) := by
  have value : seedInvariant (Single.embed a) i = Single.embed a := by
    cases i with
    | here => rfl
    | there i => cases i with
      | here => rfl
      | there j => nomatch j
  simpa only [value, substituteContext, List.map_cons, List.map_nil] using instantiateProof (sourceInduction (mutualPair a) (mutualPairAccepted a) (seedInvariant (Single.embed a)) (mutualPairSteps a) i) w args

/-- Reordering local declarations changes neither expanded equations nor
    the provability or meaning of the compiled outer fixed point. -/
def reorderedPair (a : Kernel.Formula S N K) : Specification S N [K] [K,K] where
  context := fun i => match i with
    | .here => .plus (.fixed a) (.tensor (.hole (.there .here) (identitySubstitution K))
        (.hole (.there (.there .here)) (identitySubstitution K)))
    | .there j => nomatch j
  localBody := fun j => match j with
    | .here => .plus (.fixed (.fixed .one)) (.recur (identitySubstitution K))
    | .there .here => .fixed (.hole .here (identitySubstitution K))
    | .there (.there j) => nomatch j

theorem reorderedAccepted (a : Kernel.Formula S N K) : check (reorderedPair a) = true := rfl

theorem reorderedSource (a : Kernel.Formula S N K) {J} (i : Slot [K] J) :
    (source (paired a) (pairedAccepted a)).body i = (source (reorderedPair a) (reorderedAccepted a)).body i := by
  cases i with
  | here => rfl
  | there i => nomatch i

theorem reorderedEquivalent (a : Kernel.Formula S N K) :
    Nested.Entails (result (paired a) (pairedAccepted a)) (result (reorderedPair a) (reorderedAccepted a)) /\
      Nested.Entails (result (reorderedPair a) (reorderedAccepted a)) (result (paired a) (pairedAccepted a)) :=
  equivalent _ _ _ _ (reorderedSource a)

theorem reorderedMeaning (M : Scoped.SupportedModel S N) (a : Kernel.Formula S N K) :
    @Eq (ResourceValuation M [K]) (assignmentMeaning M (result (paired a) (pairedAccepted a)))
      (assignmentMeaning M (result (reorderedPair a) (reorderedAccepted a))) := equivalentMeaning M _ _ _ _ (reorderedSource a)

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction
