import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.HierarchyRules
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.HierarchySemantics
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Examples

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested
open Kernel.Predicate (Slot)
open Equational
open Quantified (identitySubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)}

/-- Three genuinely dependent blocks: A = a + B, B = A + C, C = B.
    Each inner block captures a predicate bound at an outer level. -/
def triple (a : Formula S N K) : Family S N [K,K,K] :=
  fun i => match i with
    | .here => .plus (.fixed a) (.recur (.there .here) (identitySubstitution K))
    | .there .here => .plus (.recur .here (identitySubstitution K)) (.recur (.there (.there .here)) (identitySubstitution K))
    | .there (.there .here) => .recur (.there .here) (identitySubstitution K)
    | .there (.there (.there j)) => nomatch j

def tripleInvariant (a : Formula S N K) : Assignment S N [K,K,K] :=
  fun i => match i with
    | .here => a
    | .there .here => a
    | .there (.there .here) => a
    | .there (.there (.there j)) => nomatch j

def threeBlocks (K : List (Ty S.arity)) : Hierarchy [K,K,K] :=
  .block [K] (.block [K] (.block [K] .nil))

def oneBlock (P : List (List (Ty S.arity))) : Hierarchy P := by
  simpa only [List.append_nil] using Hierarchy.block P .nil

theorem tripleSteps (a : Formula S N K) {J} (i : Slot [K,K,K] J) :
    CutFree (parameterWorld J) [((triple a) i).fill (tripleInvariant a)] (tripleInvariant a i) := by
  cases i with
  | here => simpa only [triple, tripleInvariant, Body.fill, substituteFormulaIdentity] using
      (Derives.plusL .id .id : CutFree (parameterWorld K) [.plus a a] a)
  | there i => cases i with
    | here => simpa only [triple, tripleInvariant, Body.fill, substituteFormulaIdentity] using
        (Derives.plusL .id .id : CutFree (parameterWorld K) [.plus a a] a)
    | there i => cases i with
      | here => simpa only [triple, tripleInvariant, Body.fill, substituteFormulaIdentity] using
          (Derives.id : CutFree (parameterWorld K) [a] a)
      | there j => nomatch j

theorem tripleBuild (a : Formula S N K) (w : World S N G) (args : Substitution S K G) (i : Slot [K,K,K] K) :
    CutFree w [substituteFormula args a] (.mu (triple a) i args) := by
  have first : CutFree w [substituteFormula args a] (.mu (triple a) .here args) := .muR (.plusR1 .id)
  have second : CutFree w [substituteFormula args a] (.mu (triple a) (.there .here) args) := .muR (.plusR1 first)
  cases i with
  | here => exact first
  | there i => cases i with
    | here => exact second
    | there i => cases i with
      | here => exact .muR second
      | there j => nomatch j

theorem tripleEliminate (a : Formula S N K) (w : World S N G) (args : Substitution S K G) (i : Slot [K,K,K] K) :
    CutFree w [.mu (triple a) i args] (substituteFormula args a) := by
  have result := Mutual.induction (triple a) i w args (tripleSteps a)
  cases i with
  | here => exact result
  | there i => cases i with
    | here => exact result
    | there i => cases i with
      | here => exact result
      | there j => nomatch j

theorem tripleNestedBuild (a : Formula S N K) (h : Hierarchy [K,K,K])
    (w : World S N G) (args : Substitution S K G) (i : Slot [K,K,K] K) :
    CutFree w [substituteFormula args a] (substituteFormula args (solve h (triple a) i)) :=
  compose (tripleBuild a w args i) (instantiateProof (jointToSolve h (triple a) i) w args)

theorem tripleNestedEliminate (a : Formula S N K) (h : Hierarchy [K,K,K])
    (w : World S N G) (args : Substitution S K G) (i : Slot [K,K,K] K) :
    CutFree w [substituteFormula args (solve h (triple a) i)] (substituteFormula args a) :=
  compose (instantiateProof (solveToJoint h (triple a) i) w args) (tripleEliminate a w args i)

/-- Regrouping a cut-containing producer and consumer retains both copies
    of the unrelated resource. -/
theorem tripleUse (a c : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args a, substituteFormula args c, substituteFormula args c]
      (.tensor (substituteFormula args a) (.tensor (substituteFormula args c) (substituteFormula args c))) := by
  have value : Provable w [substituteFormula args a]
      (substituteFormula args (solve (oneBlock _) (triple a) (.there (.there .here)))) :=
    .cut rfl ((tripleNestedBuild a (oneBlock _) w args (.there (.there .here))).ofCutFree .full) .id
  have client : Provable w
      [substituteFormula args (solve (threeBlocks K) (triple a) (.there (.there .here))), substituteFormula args c, substituteFormula args c]
      (.tensor (substituteFormula args a) (.tensor (substituteFormula args c) (substituteFormula args c))) :=
    .tensorR ((tripleNestedEliminate a (threeBlocks K) w args (.there (.there .here))).ofCutFree .full) (.tensorR .id .id)
  exact hierarchyApply (oneBlock _) (threeBlocks K) (triple a) (.there (.there .here)) args value client

theorem tripleNoDiscard (hist : Scoped.History S N G) (h : Hierarchy [G,G,G]) (i : Slot [G,G,G] G) :
    Not (Provable (World.base hist) [solve h (triple token) i] .one) := by
  intro bad
  have build := tripleNestedBuild (token : Formula S N G) h (World.base hist) (identitySubstitution G) i
  simp only [substituteFormulaIdentity] at build
  exact noDiscard hist (.cut rfl (build.ofCutFree .full) bad)

theorem tripleNoDuplication (hist : Scoped.History S N G) (h : Hierarchy [G,G,G]) (i : Slot [G,G,G] G) :
    Not (Provable (World.base hist) [solve h (triple token) i]
      (.tensor (solve h (triple token) i) (solve h (triple token) i))) := by
  intro bad
  have build := tripleNestedBuild (token : Formula S N G) h (World.base hist) (identitySubstitution G) i
  have elim := tripleNestedEliminate (token : Formula S N G) h (World.base hist) (identitySubstitution G) i
  simp only [substituteFormulaIdentity] at build elim
  exact noDuplication hist (.cut rfl (build.ofCutFree .full)
    (.cut rfl bad (.tensorL (.tensorR (elim.ofCutFree .full) (elim.ofCutFree .full)))))

theorem tripleEmpty (hist : Scoped.History S N G) (h : Hierarchy [K,K,K])
    (args : Substitution S K G) (i : Slot [K,K,K] K) :
    Not (Provable (World.base hist) [] (substituteFormula args (solve h (triple .zero) i))) := by
  intro bad
  exact consistency hist (.cut rfl bad ((tripleNestedEliminate .zero h _ args i).ofCutFree .full))

/-- A = one + a ** B; B = A + a ** B. The inner block has both an outer
    reference and its own recursion. This is not a closed nested constant. -/
def recursiveInner (a : Formula S N K) : Family S N [K,K] :=
  fun i => match i with
    | .here => .plus (.fixed .one) (.tensor (.fixed a) (.recur (.there .here) (identitySubstitution K)))
    | .there .here => .plus (.recur .here (identitySubstitution K))
        (.tensor (.fixed a) (.recur (.there .here) (identitySubstitution K)))
    | .there (.there j) => nomatch j

def chain (a : Formula S N G) : Nat -> Context S N G
  | 0 => []
  | n+1 => a :: chain a n

theorem chainLength (a : Formula S N G) (n : Nat) : (chain a n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem recursiveBuild (a : Formula S N K) (w : World S N G) (args : Substitution S K G) (n : Nat) :
    CutFree w (chain (substituteFormula args a) n) (.mu (recursiveInner a) .here args) /\
    CutFree w (chain (substituteFormula args a) n) (.mu (recursiveInner a) (.there .here) args) := by
  induction n with
  | zero =>
    have first : CutFree w [] (.mu (recursiveInner a) .here args) := .muR (.plusR1 .oneR)
    exact .intro first (.muR (.plusR1 first))
  | succ n ih =>
    have first : CutFree w (chain (substituteFormula args a) (n+1)) (.mu (recursiveInner a) .here args) :=
      .muR (.plusR2 (.tensorR .id ih.right))
    exact .intro first (.muR (.plusR2 (.tensorR .id ih.right)))

theorem recursiveNestedBuild (a : Formula S N K) (w : World S N G) (args : Substitution S K G) (n : Nat) :
    CutFree w (chain (substituteFormula args a) n)
      (substituteFormula args (inner (P := [K]) (Q := [K]) (recursiveInner a)
        (outer (P := [K]) (Q := [K]) (recursiveInner a)) .here)) := by
  have conversion := jointToInnerAt (P := [K]) (Q := [K]) (recursiveInner a) .here w args
  simpa only [List.append_nil] using cutAdmissible (d := []) (recursiveBuild a w args n).right conversion

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested
