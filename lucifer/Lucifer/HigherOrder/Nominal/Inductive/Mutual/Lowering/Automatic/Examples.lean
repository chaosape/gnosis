import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic.Compatibility
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic.Semantics
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Extraction.Examples

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
open Kernel.Predicate (Slot)
open Equational
open Quantified (identitySubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)}

/-- This input is the original expanded template family. The automatic
    compiler is not given the old extraction's partition or local catalogue. -/
def pairedSource (a : Kernel.Formula S N K) : Kernel.Predicate.Family.System S N [K] :=
  Extraction.source (Extraction.paired a) (Extraction.pairedAccepted a)

theorem pairedAccepted (a : Kernel.Formula S N K) : check (pairedSource a) = true := rfl

theorem pairedCount (a : Kernel.Formula S N K) : (plan (pairedSource a) (pairedAccepted a)).signature.length = 2 := rfl

def pairedResult (a : Kernel.Formula S N K) : Formula S N K := result (pairedSource a) (pairedAccepted a) .here

theorem pairedBuild (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (Single.embed a)] (substituteFormula args (pairedResult a)) :=
  sourceIntro (pairedSource a) (pairedAccepted a) .here args (.plusR1 (.id (m := .free)))

theorem pairedEliminate (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (pairedResult a)] (substituteFormula args (Single.embed a)) := by
  have steps : forall {J} (i : Slot [K] J), CutFree (parameterWorld J)
      [Template.instantiate (Single.singleAssignment (Single.embed a)) ((pairedSource a).body i)]
      (Single.singleAssignment (Single.embed a) i) := by
    intro J i
    cases i with
    | here => exact Extraction.pairedStep a
    | there j => nomatch j
  exact instantiateProof (sourceInduction (pairedSource a) (pairedAccepted a) _ steps .here) w args

theorem pairedUse (a : Kernel.Formula S N K) (c : Formula S N K) :
    CutFree (parameterWorld K) [pairedResult a, c, c] (.tensor (Single.embed a) (.tensor c c)) := by
  have p := pairedEliminate a (parameterWorld K) (identitySubstitution K)
  simp only [substituteFormulaIdentity] at p
  exact .tensorR p (.tensorR .id .id)

theorem pairedNoDiscard (hist : Scoped.History S N G) : Not (Provable (World.base hist) [pairedResult Kernel.token] .one) := by
  intro bad
  have p := pairedBuild (Kernel.token : Kernel.Formula S N G) (World.base hist) (identitySubstitution G)
  simp only [substituteFormulaIdentity] at p
  exact noDiscard hist (.cut rfl (p.ofCutFree .full) bad)

theorem pairedNoDuplication (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [pairedResult Kernel.token] (.tensor (pairedResult Kernel.token) (pairedResult Kernel.token))) := by
  intro bad
  have p := pairedBuild (Kernel.token : Kernel.Formula S N G) (World.base hist) (identitySubstitution G)
  have q := pairedEliminate (Kernel.token : Kernel.Formula S N G) (World.base hist) (identitySubstitution G)
  simp only [substituteFormulaIdentity] at p q
  exact noDuplication hist (.cut rfl (p.ofCutFree .full)
    (.cut rfl bad (.tensorL (.tensorR (q.ofCutFree .full) (q.ofCutFree .full)))))

theorem pairedManual (a : Kernel.Formula S N K) :
    Nested.Entails (result (pairedSource a) (pairedAccepted a))
      (Extraction.result (Extraction.paired a) (Extraction.pairedAccepted a)) /\
    Nested.Entails (Extraction.result (Extraction.paired a) (Extraction.pairedAccepted a))
      (result (pairedSource a) (pairedAccepted a)) := manualEquivalent _ _ (pairedAccepted a)

def mutualSource (a : Kernel.Formula S N K) : Kernel.Predicate.Family.System S N [K,K] :=
  Extraction.source (Extraction.mutualPair a) (Extraction.mutualPairAccepted a)

theorem mutualAccepted (a : Kernel.Formula S N K) : check (mutualSource a) = true := rfl

theorem mutualCount (a : Kernel.Formula S N K) : (plan (mutualSource a) (mutualAccepted a)).signature.length = 2 := rfl

/-- A local binder is discovered under three different term binders. Its
    formal arity records all three bound arguments, without name guessing. -/
def quantifiedSource (s : Ty S.arity) (allowed : List.Mem s N) : Kernel.Predicate.Family.System S N [[]] where
  body := fun i => match i with
    | .here => .all s (.ex s (.nabla s allowed
        (.mu (.fixed (.hole .here (fun v => nomatch v))) (identitySubstitution [s,s,s]))))
    | .there j => nomatch j
  positive := by intro J i; cases i with
    | here => rfl
    | there j => nomatch j

theorem quantifiedAccepted (s : Ty S.arity) (allowed : List.Mem s N) : check (quantifiedSource s allowed) = true := rfl

theorem quantifiedSignature (s : Ty S.arity) (allowed : List.Mem s N) :
    (plan (quantifiedSource s allowed) (quantifiedAccepted s allowed)).signature = [[s,s,s]] := rfl

/-- Repeated syntactically equal binders receive distinct local coordinates. -/
def repeated : Kernel.Predicate.Template S N [K] K :=
  .tensor (.mu (.fixed (.hole .here (identitySubstitution K))) (identitySubstitution K))
    (.mu (.fixed (.hole .here (identitySubstitution K))) (identitySubstitution K))

theorem repeatedAccepted : supported (repeated : Kernel.Predicate.Template S N [K] K) = true := rfl

theorem repeatedSignature : (prepare (repeated : Kernel.Predicate.Template S N [K] K) repeatedAccepted).signature = [K,K] := rfl

/-- The deeper captured binder is positive but the local-body translation
    does not yet flatten it. The automatic pass must report failure. -/
def deeper : Kernel.Predicate.Template S N [K] K :=
  .mu (.fixed (.mu (.fixed (.hole .here (identitySubstitution K))) (identitySubstitution K))) (identitySubstitution K)

theorem deeperPositive : (deeper : Kernel.Predicate.Template S N [K] K).checkVariance (fun _ => true) true = true := rfl

theorem deeperRejected : extract (deeper : Kernel.Predicate.Template S N [K] K) = none := rfl

theorem doubleNegativeRejected : extract (doubleNegative : Kernel.Predicate.Template S N [K] K) = none := rfl

theorem unsupportedTailRejected : compile (unsupportedTail : Kernel.Predicate.Family.System S N [K,K]) = none := rfl

def empty : Kernel.Predicate.Family.System S N [] where
  body := fun i => nomatch i
  positive := fun i => nomatch i

theorem emptyAccepted : check (empty : Kernel.Predicate.Family.System S N []) = true := rfl

theorem emptyCount : (plan (empty : Kernel.Predicate.Family.System S N []) emptyAccepted).signature = [] := rfl

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic
