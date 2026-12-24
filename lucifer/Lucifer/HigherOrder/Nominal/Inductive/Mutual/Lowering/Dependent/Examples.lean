import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent.SourceRules
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent.SourceSemantics
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Automatic.Examples

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
open Kernel.Predicate (Slot)
open Nested
open Equational
open Quantified (identitySubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)}

def two : Chain S N [K] [K,K] :=
  .cons (.cons .nil (.fixed (.hole .here (identitySubstitution K))) rfl)
    (.fixed (.hole (.there .here) (identitySubstitution K))) rfl

def deeper : Specification S N [K] [K,K] where
  chain := two
  context := fun i => match i with
    | .here => .hole (.there .here) (identitySubstitution K)
    | .there j => nomatch j

theorem deeperAccepted : check (deeper : Specification S N [K] [K,K]) = true := rfl

theorem deeperSource : (source (deeper : Specification S N [K] [K,K]) deeperAccepted).body .here = Automatic.deeper := rfl

theorem deeperStillRejectedByOldPass :
    Automatic.extract ((source (deeper : Specification S N [K] [K,K]) deeperAccepted).body .here) = none := rfl

theorem doubleEliminate (a : Formula S N K) :
    CutFree (parameterWorld K) [Template.instantiate (Single.singleAssignment a) (Automatic.deeper : Kernel.Predicate.Template S N [K] K)] a := by
  refine Derives.muL (I := Single.singleAssignment a) ?_ (fun _ => .refl _) ?_
  . intro J i
    cases i with
    | here => exact Extraction.capturedEliminate a
    | there i => nomatch i
  . change CutFree (parameterWorld K) [substituteFormula (identitySubstitution K) a] a
    rw [substituteFormulaIdentity]
    exact .id

def seeded (a : Kernel.Formula S N K) : Specification S N [K] [K,K] where
  chain := two
  context := fun i => match i with
    | .here => .plus (.fixed a) (.hole (.there .here) (identitySubstitution K))
    | .there j => nomatch j

theorem seededAccepted (a : Kernel.Formula S N K) : check (seeded a) = true := rfl

def seededResult (a : Kernel.Formula S N K) : Formula S N K := result (seeded a) (seededAccepted a) .here

theorem seededBuild (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (Single.embed a)] (substituteFormula args (seededResult a)) := .muR (.plusR1 .id)

theorem seededSteps (a : Kernel.Formula S N K) {J} (i : Slot [K] J) :
    CutFree (parameterWorld J) [Template.instantiate (Single.singleAssignment (Single.embed a)) ((source (seeded a) (seededAccepted a)).body i)]
      (Single.singleAssignment (Single.embed a) i) := by
  cases i with
  | here => exact .plusL .id (doubleEliminate (Single.embed a))
  | there i => nomatch i

theorem seededEliminate (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (seededResult a)] (substituteFormula args (Single.embed a)) :=
  instantiateProof (sourceInduction (seeded a) (seededAccepted a) (Single.singleAssignment (Single.embed a)) (seededSteps a) .here) w args

theorem seededUse (a : Kernel.Formula S N K) (c : Formula S N K) :
    CutFree (parameterWorld K) [seededResult a, c, c] (.tensor (Single.embed a) (.tensor c c)) := by
  have p := seededEliminate a (parameterWorld K) (identitySubstitution K)
  simp only [substituteFormulaIdentity] at p
  exact .tensorR p (.tensorR .id .id)

theorem seededNoDiscard (hist : Scoped.History S N G) : Not (Provable (World.base hist) [seededResult Kernel.token] .one) := by
  intro bad
  have p := seededBuild (Kernel.token : Kernel.Formula S N G) (World.base hist) (identitySubstitution G)
  simp only [substituteFormulaIdentity] at p
  exact noDiscard hist (.cut rfl (p.ofCutFree .full) bad)

theorem seededNoDuplication (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [seededResult Kernel.token] (.tensor (seededResult Kernel.token) (seededResult Kernel.token))) := by
  intro bad
  have p := seededBuild (Kernel.token : Kernel.Formula S N G) (World.base hist) (identitySubstitution G)
  have q := seededEliminate (Kernel.token : Kernel.Formula S N G) (World.base hist) (identitySubstitution G)
  simp only [substituteFormulaIdentity] at p q
  exact noDuplication hist (.cut rfl (p.ofCutFree .full)
    (.cut rfl bad (.tensorL (.tensorR (q.ofCutFree .full) (q.ofCutFree .full)))))

/-- No fixed depth bound: every new local uses the preceding local and has
    a positive recursive branch of its own. -/
def tower : (n : Nat) -> Chain S N [K] (List.replicate (n + 1) K)
  | 0 => .cons .nil (.plus (.fixed (.hole .here (identitySubstitution K))) (.recur (identitySubstitution K))) rfl
  | n + 1 => .cons (tower n) (.plus (.fixed (.hole (.there .here) (identitySubstitution K))) (.recur (identitySubstitution K))) rfl

def towerSpec (n : Nat) : Specification S N [K] (List.replicate (n + 1) K) where
  chain := tower n
  context := fun i => match i with
    | .here => .hole (.there .here) (identitySubstitution K)
    | .there j => nomatch j

theorem towerAccepted (n : Nat) : check (towerSpec (S := S) (N := N) (K := K) n) = true := rfl

/-- The newest nullary local refers to an earlier unary local under ex. -/
def heterogeneous (s : Ty S.arity) : Chain S N [[]] [[],[s]] :=
  .cons (.cons .nil (.fixed (.hole .here (fun v => nomatch v))) rfl)
    (.fixed (.ex s (.hole (.there .here) (identitySubstitution [s])))) rfl

def empty : Specification S N [] [] where
  chain := .nil
  context := fun i => nomatch i

theorem emptyAccepted : check (empty : Specification S N [] []) = true := rfl

/-- Invalid context variance is not hidden by a valid dependency chain. -/
def rejected : Specification S N [K] [K,K] where
  chain := two
  context := fun i => match i with
    | .here => .lolli (.hole .here (identitySubstitution K)) (.fixed .zero)
    | .there j => nomatch j

theorem rejectedCompile : compile (rejected : Specification S N [K] [K,K]) = none := rfl

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent
