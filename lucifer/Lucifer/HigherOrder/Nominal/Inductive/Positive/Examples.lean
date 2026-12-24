import Lucifer.HigherOrder.Nominal.Inductive.Positive.CompletenessBoundary
import Lucifer.HigherOrder.Nominal.Inductive.Positive.StrictSemantics
import Lucifer.HigherOrder.Nominal.Inductive.Positive.SpecificationRules
import Lucifer.HigherOrder.Nominal.Inductive.Positive.SpecificationSemantics
import Lucifer.HigherOrder.Nominal.Scoped.BagModel

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Equational
open Kernel.Predicate (Slot)
open Lucifer.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)}

def token : Formula S N G :=
  .atom { name := 0, arity := 0, domain := Fin.elim0 } (fun i => nomatch i)

theorem consistency (hist : Scoped.History S N G) : Not (Provable (World.base hist) [] .zero) := by
  intro proof
  let .intro env legal := tokenHistoryInhabited hist
  exact soundness proof (scopedBagModel S N) env (.intro legal (fun _ mem => nomatch mem)) Lucifer.Nominal.Bag.empty rfl

theorem noDiscard (hist : Scoped.History S N G) : Not (Provable (World.base hist) [token] .one) := by
  intro proof
  let .intro env legal := tokenHistoryInhabited hist
  have valid := soundness proof (scopedBagModel S N) env (.intro legal (fun _ mem => nomatch mem)) (Lucifer.Nominal.Bag.single 0)
  rw [interpContextSingleton (scopedBagModel S N) (token : Formula S N G) env] at valid
  have impossible := congrArg (fun b : Lucifer.Nominal.Bag => b.count 0) (valid rfl)
  contradiction

theorem noDuplication (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [token] (.tensor token token)) := by
  intro proof
  let .intro env legal := tokenHistoryInhabited hist
  have valid := soundness proof (scopedBagModel S N) env (.intro legal (fun _ mem => nomatch mem)) (Lucifer.Nominal.Bag.single 0)
  rw [interpContextSingleton (scopedBagModel S N) (token : Formula S N G) env] at valid
  let .intro x (.intro y (.intro join (.intro hx hy))) := valid rfl
  change x = Lucifer.Nominal.Bag.single 0 at hx
  change y = Lucifer.Nominal.Bag.single 0 at hy
  subst x
  subst y
  have impossible := congrArg (fun b : Lucifer.Nominal.Bag => b.count 0) join
  contradiction

/-- A typed cons preserves distinct slots even when their arities coincide. -/
def cons {A : Type} {K : A} {Q : List A} {X : A -> Type} (head : X K)
    (tail : {J : A} -> Slot Q J -> X J) : {J : A} -> Slot (K :: Q) J -> X J :=
  fun i => match i with | .here => head | .there j => tail j

def singleton {K} (a : Body S N [K] K) : Family S N [K] := cons (Q := []) a (fun i => nomatch i)
def invariant {K} (a : Formula S N K) : Assignment S N [K] := cons (Q := []) a (fun i => nomatch i)

/-- This pattern was excluded by the strict recursive-body grammar. -/
def continuation {P} (a : Body S N P K) (answer : Formula S N K) : Body S N P K :=
  .lolli (.lolli a (.fixed answer)) (.fixed answer)

theorem continuationFill {P} (a : Body S N P K) (answer : Formula S N K) (rho : Assignment S N P) :
    (continuation a answer).fill rho = .lolli (.lolli (a.fill rho) answer) answer := rfl

/-- X = seed + ((X -o seed) -o seed), with genuine non-strict recursion. -/
def continuationFamily (a : Formula S N K) : Family S N [K] :=
  singleton (.plus (.fixed a) (continuation (.recur .here (identitySubstitution K)) a))

def continuationResult (a : Formula S N K) : Formula S N K := definition (continuationFamily a) .here

theorem continuationStep (a : Formula S N K) {J} (i : Slot [K] J) :
    CutFree (parameterWorld J) [((continuationFamily a) i).fill (invariant a)] (invariant a i) := by
  cases i with
  | here =>
    change CutFree (parameterWorld K) [.plus a (.lolli (.lolli (substituteFormula (identitySubstitution K) a) a) a)] a
    rw [substituteFormulaIdentity]
    exact .plusL .id (.lolliL (Delta := []) (.lolliR .id) .id)
  | there i => nomatch i

theorem continuationBuild (a : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args a] (substituteFormula args (continuationResult a)) := .muR (.plusR1 .id)

theorem continuationEliminate (a : Formula S N K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (continuationResult a)] (substituteFormula args a) :=
  Positive.induction (continuationFamily a) .here w args (continuationStep a)

theorem continuationUse (a c : Formula S N K) :
    CutFree (parameterWorld K) [a,c,c] (.tensor a (.tensor c c)) := by
  apply cutAdmissible (g := [a]) (d := [c,c])
  . have p := continuationBuild a (parameterWorld K) (identitySubstitution K)
    simpa only [substituteFormulaIdentity] using p
  . have q := continuationEliminate a (parameterWorld K) (identitySubstitution K)
    simp only [substituteFormulaIdentity] at q
    exact .tensorR q (.tensorR .id .id)

theorem continuationNoDiscard (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [continuationResult token] .one) := by
  intro bad
  have p := continuationBuild (token : Formula S N G) (World.base hist) (identitySubstitution G)
  simp only [substituteFormulaIdentity] at p
  exact noDiscard hist (.cut rfl (p.ofCutFree .full) bad)

theorem continuationNoDuplication (hist : Scoped.History S N G) :
    Not (Provable (World.base hist) [continuationResult token] (.tensor (continuationResult token) (continuationResult token))) := by
  intro bad
  have p := continuationBuild (token : Formula S N G) (World.base hist) (identitySubstitution G)
  have q := continuationEliminate (token : Formula S N G) (World.base hist) (identitySubstitution G)
  simp only [substituteFormulaIdentity] at p q
  exact noDuplication hist (.cut rfl (p.ofCutFree .full)
    (.cut rfl bad (.tensorL (.tensorR (q.ofCutFree .full) (q.ofCutFree .full)))))

/-- The seed-free double-negation fixed point with zero answer is empty. -/
def emptyContinuation : Family S N [K] :=
  singleton (continuation (.recur .here (identitySubstitution K)) .zero)

theorem emptyContinuationEliminate (w : World S N G) (args : Substitution S K G) :
    CutFree w [.mu emptyContinuation .here args] .zero := by
  apply Derives.muL (I := invariant .zero) _ (fun _ => .refl _) .id
  intro J i
  cases i with
  | here => exact .lolliL (Delta := []) (.lolliR .id) .id
  | there i => nomatch i

theorem emptyContinuationUnprovable (hist : Scoped.History S N G) (args : Substitution S K G) :
    Not (Provable (World.base hist) [] (.mu emptyContinuation .here args)) := by
  intro p
  exact consistency hist (.cut rfl p ((emptyContinuationEliminate _ args).ofCutFree .full))

/-- Mutual calls may appear under two implication domains. -/
def continuationCycle (a : Formula S N K) : Family S N [K,K] :=
  cons (.plus (.fixed a) (continuation (.recur (.there .here) (identitySubstitution K)) a))
    (cons (.recur .here (identitySubstitution K)) (fun i => nomatch i))

def cycleInvariant (a : Formula S N K) : Assignment S N [K,K] := cons a (cons (Q := []) a (fun i => nomatch i))

theorem cycleSteps (a : Formula S N K) {J} (i : Slot [K,K] J) :
    CutFree (parameterWorld J) [(continuationCycle a i).fill (cycleInvariant a)] (cycleInvariant a i) := by
  cases i with
  | here =>
    change CutFree (parameterWorld K) [.plus a (.lolli (.lolli (substituteFormula (identitySubstitution K) a) a) a)] a
    rw [substituteFormulaIdentity]
    exact .plusL .id (.lolliL (Delta := []) (.lolliR .id) .id)
  | there i => cases i with
    | here =>
      change CutFree (parameterWorld K) [substituteFormula (identitySubstitution K) a] a
      rw [substituteFormulaIdentity]
      exact .id
    | there i => nomatch i

theorem cycleEliminate (a : Formula S N K) (w : World S N G) (args : Substitution S K G) (i : Slot [K,K] K) :
    CutFree w [.mu (continuationCycle a) i args] (substituteFormula args (cycleInvariant a i)) :=
  Positive.induction _ i w args (cycleSteps a)

namespace Examples

def doubleNegative : Expression S N [K] K :=
  .lolli (.lolli (.recur .here (identitySubstitution K)) (.fixed .zero)) (.fixed .zero)

theorem doubleNegativeAccepted : (doubleNegative : Expression S N [K] K).check true = true := rfl

def negative : Expression S N [K] K := .lolli (.recur .here (identitySubstitution K)) (.fixed .zero)

theorem negativeRejected : (negative : Expression S N [K] K).compile true = none := rfl

theorem negativeNotRepresentable : Not (exists b : Body S N [K] K, Expression.erase b = negative) := by
  intro h
  have no := (Expression.checkIffRepresentable (negative : Expression S N [K] K) true).mpr h
  cases no

/-- Each additional pair of implication domains retains positive polarity. -/
def tower : Nat -> Expression S N [K] K
  | 0 => .recur .here (identitySubstitution K)
  | n + 1 => .lolli (.lolli (tower n) (.fixed .zero)) (.fixed .zero)

theorem towerAccepted (n : Nat) : (tower (S := S) (N := N) (K := K) n).check true = true := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [tower, Expression.check, Bool.not_true, Bool.not_false, Bool.and_true] using ih

def heterogeneous (s : Ty S.arity) (allowed : List.Mem s N) : Specification.Equations S N [[],[s]] :=
  cons (.lolli (.all s (.lolli (.recur (.there .here) (identitySubstitution [s])) (.fixed .zero))) (.fixed .zero))
    (cons (.nabla s allowed (.lolli (.lolli (.recur .here (fun v => nomatch v)) (.fixed .zero)) (.fixed .zero))) (fun i => nomatch i))

theorem heterogeneousAccepted (s : Ty S.arity) (allowed : List.Mem s N) : Specification.check (heterogeneous s allowed) = true := rfl

def badTail : Specification.Equations S N [K,K] := cons (.fixed .one)
  (cons (.lolli (.recur .here (identitySubstitution K)) (.fixed .zero)) (fun i => nomatch i))

theorem badTailRejected : Specification.compile (badTail : Specification.Equations S N [K,K]) = none := rfl

end Examples
end Lucifer.HigherOrder.Nominal.Inductive.Positive
