import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep.Compatibility
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep.Semantics
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Dependent.Examples

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep
open Kernel.Predicate (Slot)
open Equational
open Quantified (identitySubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)}

/-- The earlier rejection is now accepted directly, without a manual chain. -/
theorem deeperAccepted : supported (Automatic.deeper : Kernel.Predicate.Template S N [K] K) = true := rfl

theorem deeperSignature : (prepare (Automatic.deeper : Kernel.Predicate.Template S N [K] K) deeperAccepted).signature = [K,K] := rfl

/-- Arbitrary raw nesting. Each binder both captures its dependency and has
    its own positive recurrence. The compiler discovers the entire chain. -/
def tower : Nat -> Kernel.Predicate.Template S N [K] K
  | 0 => .hole .here (identitySubstitution K)
  | n + 1 => .mu (.plus (.fixed (tower n)) (.recur (identitySubstitution K))) (identitySubstitution K)

theorem towerSupported (n : Nat) : supported (tower (S := S) (N := N) (K := K) n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [tower, supported, bodySupported, Bool.and_true] using ih

theorem towerCount (n : Nat) : localCount (tower (S := S) (N := N) (K := K) n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [tower, localCount, bodyCount, Nat.add_zero] using congrArg (fun k => k + 1) ih

theorem towerPreparedCount (n : Nat) :
    (prepare (tower (S := S) (N := N) (K := K) n) (towerSupported n)).signature.length = n :=
  (preparedCount _ _).trans (towerCount n)

theorem towerEliminate (n : Nat) (a : Formula S N K) :
    CutFree (parameterWorld K) [Template.instantiate (Single.singleAssignment a) (tower n)] a := by
  induction n with
  | zero =>
    change CutFree (parameterWorld K) [substituteFormula (identitySubstitution K) a] a
    rw [substituteFormulaIdentity]
    exact .id
  | succ n ih =>
    refine Derives.muL (I := Single.singleAssignment a) ?_ (fun _ => .refl _) ?_
    . intro J i
      cases i with
      | here =>
        change CutFree (parameterWorld K)
          [.plus (Template.instantiate (Single.singleAssignment a) (tower n)) (substituteFormula (identitySubstitution K) a)] a
        rw [substituteFormulaIdentity]
        exact .plusL ih .id
      | there j => nomatch j
    . change CutFree (parameterWorld K) [substituteFormula (identitySubstitution K) a] a
      rw [substituteFormulaIdentity]
      exact .id

def towerSource (n : Nat) (a : Kernel.Formula S N K) : Kernel.Predicate.Family.System S N [K] where
  body := Dependent.cons (.plus (.fixed a) (tower n)) (fun i => nomatch i)
  positive := by
    intro J i
    cases i with
    | here => exact supportedPositive (.plus (.fixed a) (tower n)) (by
        simpa only [supported, Bool.true_and] using towerSupported (S := S) (N := N) (K := K) n)
    | there j => nomatch j

theorem towerAccepted (n : Nat) (a : Kernel.Formula S N K) : check (towerSource n a) = true := by
  simpa only [check, allSlots, towerSource, Dependent.cons, supported, Bool.true_and, Bool.and_true] using
    towerSupported (S := S) (N := N) (K := K) n

def towerResult (n : Nat) (a : Kernel.Formula S N K) : Formula S N K := result (towerSource n a) (towerAccepted n a) .here

theorem towerBuild (n : Nat) (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (Single.embed a)] (substituteFormula args (towerResult n a)) :=
  sourceIntro (towerSource n a) (towerAccepted n a) .here args (.plusR1 (.id (m := .free)))

theorem towerSteps (n : Nat) (a : Kernel.Formula S N K) {J} (i : Slot [K] J) :
    CutFree (parameterWorld J) [Template.instantiate (Single.singleAssignment (Single.embed a)) ((towerSource n a).body i)]
      (Single.singleAssignment (Single.embed a) i) := by
  cases i with
  | here => exact .plusL .id (towerEliminate n (Single.embed a))
  | there j => nomatch j

theorem towerResultEliminate (n : Nat) (a : Kernel.Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (towerResult n a)] (substituteFormula args (Single.embed a)) :=
  instantiateProof (sourceInduction (towerSource n a) (towerAccepted n a) _ (towerSteps n a) .here) w args

theorem towerUse (n : Nat) (a : Kernel.Formula S N K) (c : Formula S N K) :
    CutFree (parameterWorld K) [towerResult n a, c, c] (.tensor (Single.embed a) (.tensor c c)) := by
  have p := towerResultEliminate n a (parameterWorld K) (identitySubstitution K)
  simp only [substituteFormulaIdentity] at p
  exact .tensorR p (.tensorR .id .id)

theorem towerNoDiscard (n : Nat) (hist : Scoped.History S N G) : Not (Provable (World.base hist) [towerResult n Kernel.token] .one) := by
  intro bad
  have p := towerBuild n (Kernel.token : Kernel.Formula S N G) (World.base hist) (identitySubstitution G)
  simp only [substituteFormulaIdentity] at p
  exact noDiscard hist (.cut rfl (p.ofCutFree .full) bad)

theorem towerNoDuplication (n : Nat) (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [towerResult n Kernel.token] (.tensor (towerResult n Kernel.token) (towerResult n Kernel.token))) := by
  intro bad
  have p := towerBuild n (Kernel.token : Kernel.Formula S N G) (World.base hist) (identitySubstitution G)
  have q := towerResultEliminate n (Kernel.token : Kernel.Formula S N G) (World.base hist) (identitySubstitution G)
  simp only [substituteFormulaIdentity] at p q
  exact noDuplication hist (.cut rfl (p.ofCutFree .full)
    (.cut rfl bad (.tensorL (.tensorR (q.ofCutFree .full) (q.ofCutFree .full)))))

/-- Nested binders have different formal arities; the inner one captures the
    outer predicate under all, ex and nabla term binders. -/
def heterogeneous (s : Ty S.arity) (allowed : List.Mem s N) : Kernel.Predicate.Family.System S N [[]] where
  body := Dependent.cons
    (.mu (.fixed (.all s (.ex s (.nabla s allowed
      (.mu (.fixed (.hole .here (fun v => nomatch v))) (identitySubstitution [s,s,s]))))))
      (identitySubstitution [])) (fun i => nomatch i)
  positive := by intro J i; cases i with
    | here => rfl
    | there j => nomatch j

theorem heterogeneousAccepted (s : Ty S.arity) (allowed : List.Mem s N) : check (heterogeneous s allowed) = true := rfl

theorem heterogeneousSignature (s : Ty S.arity) (allowed : List.Mem s N) :
    (plan (heterogeneous s allowed) (heterogeneousAccepted s allowed)).signature = [[],[s,s,s]] := rfl

/-- Both children contribute their own dependency chains. -/
def branching : Kernel.Predicate.Template S N [K] K := .tensor (tower 3) (tower 2)

theorem branchingAccepted : supported (branching : Kernel.Predicate.Template S N [K] K) = true := rfl

theorem branchingSignature : (prepare (branching : Kernel.Predicate.Template S N [K] K) branchingAccepted).signature = [K,K,K,K,K] := rfl

theorem doubleNegativeRejected : extract (doubleNegative : Kernel.Predicate.Template S N [K] K) = none := rfl

theorem unsupportedTailRejected : compile (unsupportedTail : Kernel.Predicate.Family.System S N [K,K]) = none := rfl

/-- A bad recursive domain nested deep inside a local body remains rejected. -/
def nestedNegative : Kernel.Predicate.Template S N [K] K :=
  .mu (.fixed (.mu (.lolli (.hole .here (identitySubstitution K)) (.recur (identitySubstitution K))) (identitySubstitution K))) (identitySubstitution K)

theorem nestedNegativeRejected : extract (nestedNegative : Kernel.Predicate.Template S N [K] K) = none := rfl

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep
