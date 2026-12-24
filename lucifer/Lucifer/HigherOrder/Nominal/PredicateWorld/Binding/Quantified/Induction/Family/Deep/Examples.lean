import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Validity
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Compiler
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Examples
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Examples
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Lowering.Deep.Examples

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Examples
open Inductive.Kernel.Predicate (Slot Valuation)
open Lucifer.HigherOrder.Quantified (identitySubstitution)
open Lucifer.Nominal (Bag)
variable {S : Signature} {N : List (Ty S.arity)} {P G K}

/-- A legacy proof containing an explicit cut becomes a cut-free deep proof. -/
theorem explicitCut (w : Equational.World S N G) (a : Inductive.Positive.Formula S N G) :
    AssumedFacts.CutFree (world w) [embed a] (embed a) :=
  derivation (Inductive.Positive.Derives.cut (Gamma := [a]) (Delta := []) rfl .id .id)

theorem multiplicity (w : Equational.World S N G) (a c : Inductive.Positive.Formula S N G) :
    AssumedFacts.CutFree (world w) [embed a, embed c, embed c] (.tensor (embed a) (.tensor (embed c) (embed c))) :=
  derivation (Inductive.Positive.Derives.tensorR (Gamma := [a]) (Delta := [c,c]) .id (.tensorR .id .id) : Inductive.Positive.CutFree w _ _)

theorem termUniversal (w : Equational.World S N G) (s : Ty S.arity) (a : Inductive.Positive.Formula S N (s :: G)) :
    AssumedFacts.CutFree (world w) [] (.all s (.lolli (embed a) (embed a))) :=
  derivation (Inductive.Positive.Derives.allR (.lolliR .id) : Inductive.Positive.CutFree w [] (.all s (.lolli a a)))

theorem existentialLeft (w : Equational.World S N G) (s : Ty S.arity) :
    AssumedFacts.CutFree (world w) [embed (.ex s .one)] (embed .one) := by
  apply derivation (g := [.ex s .one])
  apply Inductive.Positive.Derives.exL (m := .free)
  exact .oneL .oneR

theorem genericShared (w : Equational.World S N G) {s} (allowed : List.Mem s N)
    (a b : Inductive.Positive.Formula S N (s :: G)) :
    AssumedFacts.CutFree (world w) [embed (.nabla s allowed a), embed (.nabla s allowed b)]
      (embed (.nabla s allowed (.tensor a b))) := by
  apply derivation (g := [.nabla s allowed a, .nabla s allowed b])
  exact Inductive.Positive.Derives.blockR (m := .free) (Gamma := []) (bodies := [a,b]) (.tensorR (Gamma := [a]) (Delta := [b]) .id .id)

theorem assumedEquality (w : Equational.World S N G) {s} (t u : Term S G s) :
    AssumedFacts.CutFree (world w) [embed (.equal t u)] (embed (.equal u t)) := by
  apply derivation (g := [.equal t u])
  exact Inductive.Positive.Derives.testL (m := .free) (.equal t u)
    (.equalR (.symm (.hyp (.head _))) .oneR)

theorem atomicEquality (w : Equational.World S N G) (p : Scoped.PredicateSymbol S)
    (args other : (i : Fin p.arity) -> Term S G (p.domain i))
    (eq : forall i, w.Proves (.equal (args i) (other i))) :
    AssumedFacts.CutFree (world w) [embed (.atom p args)] (embed (.atom p other)) :=
  derivation (Inductive.Positive.Derives.atomEq (m := .free) eq)

theorem continuationConstructor (a : Inductive.Positive.Formula S N K) (w : Equational.World S N G) (args : Substitution S K G) :
    AssumedFacts.CutFree (world w) [embed (Inductive.Positive.substituteFormula args a)]
      (embed (Inductive.Positive.substituteFormula args (Inductive.Positive.continuationResult a))) :=
  derivation (Inductive.Positive.continuationBuild a w args)

theorem continuationInduction (a : Inductive.Positive.Formula S N K) (h : History S N P G) (args : Substitution S K G) :
    CutFree h [embed (.mu (Inductive.Positive.continuationFamily a) .here args)]
      (embed (Inductive.Positive.substituteFormula args a)) :=
  Deep.induction (Inductive.Positive.continuationFamily a) (Inductive.Positive.invariant a)
    (fun i => derivation (Inductive.Positive.continuationStep a i)) h .here args

theorem nestedInduction (a : Inductive.Positive.Formula S N K) (h : History S N P G) (args : Substitution S K G) :
    CutFree h [embed (.mu (Inductive.Positive.continuationFamily (Inductive.Positive.continuationResult a)) .here args)]
      (embed (Inductive.Positive.substituteFormula args (Inductive.Positive.continuationResult a))) :=
  continuationInduction (Inductive.Positive.continuationResult a) h args

theorem simultaneousInduction (a : Inductive.Positive.Formula S N K) (h : History S N P G)
    (args : Substitution S K G) (i : Slot [K,K] K) :
    CutFree h [embed (.mu (Inductive.Positive.continuationCycle a) i args)]
      (embed (Inductive.Positive.substituteFormula args (Inductive.Positive.cycleInvariant a i))) :=
  Deep.induction (Inductive.Positive.continuationCycle a) (Inductive.Positive.cycleInvariant a)
    (fun j => derivation (Inductive.Positive.cycleSteps a j)) h i args

theorem noDiscard : Not (Provable (S := S) (N := N) .empty [embed Inductive.Positive.token] (embed .one)) := by
  intro p
  have valid := soundness p (scopedBagModel S N) (fun {K} (i : Slot [] K) => nomatch i) PUnit.unit True.intro (Bag.single 0)
  rw [interpContextSingleton] at valid
  have impossible := congrArg (fun b : Bag => b.count 0) (valid rfl)
  contradiction

theorem noDuplication : Not (Provable (S := S) (N := N) .empty [embed Inductive.Positive.token]
    (embed (.tensor Inductive.Positive.token Inductive.Positive.token))) := by
  intro p
  have valid := soundness p (scopedBagModel S N) (fun {K} (i : Slot [] K) => nomatch i) PUnit.unit True.intro (Bag.single 0)
  rw [interpContextSingleton] at valid
  let .intro x (.intro y (.intro join (.intro hx hy))) := valid rfl
  change x = Bag.single 0 at hx
  change y = Bag.single 0 at hy
  subst x
  subst y
  have impossible := congrArg (fun b : Bag => b.count 0) join
  contradiction

theorem noInductiveDiscard : Not (Provable (S := S) (N := N) .empty
    [embed (Inductive.Positive.continuationResult Inductive.Positive.token)] (embed .one)) := by
  intro p
  have build := continuationConstructor (Inductive.Positive.token (S := S) (N := N) (G := [])) (.base .empty) (identitySubstitution [])
  simp only [Inductive.Positive.substituteFormulaIdentity] at build
  exact noDiscard (.cut rfl (build.ofCutFree .full) p)

theorem noUnfoundedInduction : Not (Provable (S := S) (N := N) .empty []
    (embed (.mu Inductive.Positive.emptyContinuation .here (identitySubstitution [])))) := by
  intro p
  have elim := derivation (Inductive.Positive.emptyContinuationEliminate (S := S) (N := N) (.base .empty) (identitySubstitution []))
  exact Quantified.Examples.consistency (.cut rfl p (elim.ofCutFree .full))

theorem compilerTower (n : Nat) (a : Inductive.Kernel.Formula S N K) :
    (Compiler.compile (P := P) (Inductive.Mutual.Lowering.Deep.towerSource n a)).isSome = true := by
  rw [Compiler.compileSuccess]
  exact Inductive.Mutual.Lowering.Deep.towerAccepted n a


theorem noInductiveDuplication : Not (Provable (S := S) (N := N) .empty
    [embed (Inductive.Positive.continuationResult Inductive.Positive.token)]
    (embed (.tensor (Inductive.Positive.continuationResult Inductive.Positive.token)
      (Inductive.Positive.continuationResult Inductive.Positive.token)))) := by
  intro p
  have build := continuationConstructor (Inductive.Positive.token (S := S) (N := N) (G := [])) (.base .empty) (identitySubstitution [])
  have elim := continuationInduction (Inductive.Positive.token (S := S) (N := N) (G := [])) (P := []) .empty (identitySubstitution [])
  simp only [Inductive.Positive.substituteFormulaIdentity] at build elim
  exact noDuplication (.cut rfl (build.ofCutFree .full)
    (.cut rfl p (.tensorL (.tensorR (elim.ofCutFree .full) (elim.ofCutFree .full)))))

theorem inductionEqualArguments (a : Inductive.Positive.Formula S N K) (w : Equational.World S N G)
    (args other : Substitution S K G) (eq : Equational.SubstitutionsEqual w args other) :
    AssumedFacts.CutFree (world w) [embed (.mu (Inductive.Positive.continuationFamily a) .here args)]
      (embed (Inductive.Positive.substituteFormula other a)) :=
  derivation (Inductive.Positive.Derives.muL (m := .free) (I := Inductive.Positive.invariant a)
    (Inductive.Positive.continuationStep a) eq .id)

theorem compilerHeterogeneous (s : Ty S.arity) (allowed : List.Mem s N) :
    (Compiler.compile (P := P) (Inductive.Mutual.Lowering.Deep.heterogeneous s allowed)).isSome = true := by
  rw [Compiler.compileSuccess]
  exact Inductive.Mutual.Lowering.Deep.heterogeneousAccepted s allowed

theorem compilerRejects : Compiler.compile (P := P)
    (Inductive.Mutual.Lowering.unsupportedTail : Inductive.Kernel.Predicate.Family.System S N [K,K]) = none := rfl

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Examples
