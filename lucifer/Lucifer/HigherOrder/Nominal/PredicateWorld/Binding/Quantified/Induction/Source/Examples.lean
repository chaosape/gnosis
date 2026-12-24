import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Examples
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Rules
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Validity
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Examples

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Examples
open Inductive.Kernel.Predicate (Slot Template Definition Valuation)
open Lucifer.HigherOrder.Quantified (identitySubstitution)
open Induction.Examples (noArgs openNil)
variable {S : Signature} {N : List (Ty S.arity)} {P G K}

def singleton (a : Template S N [K] K) : Equations S N [K] :=
  cons a (fun {J} (i : Slot [] J) => nomatch i)

def continuation (a : Inductive.Kernel.Formula S N K) : Equations S N [K] :=
  singleton (.plus (.fixed a) (.lolli (.lolli (.hole .here (identitySubstitution K)) (.fixed a)) (.fixed a)))

theorem continuationAccepted (a : Inductive.Kernel.Formula S N K) : check (continuation a) = true := rfl

theorem oldTailNowAccepted : (compile (P := P) (G := G)
    (Inductive.Mutual.Lowering.unsupportedTail : Inductive.Kernel.Predicate.Family.System S N [K,K]).body).isSome = true := by
  rw [compileSuccess]
  exact systemAccepted _

def signedTower : Nat -> Template S N [K] K
  | 0 => .hole .here (identitySubstitution K)
  | n + 1 => .mu (.plus
      (.fixed (.lolli (.lolli (signedTower n) (.fixed .one)) (.fixed .one)))
      (.recur (identitySubstitution K))) (identitySubstitution K)

theorem signedTowerPositive (n : Nat) :
    (signedTower (S := S) (N := N) (K := K) n).checkVariance (fun _ => true) true = true := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [signedTower, Template.checkVariance, Definition.checkVariance, Bool.and_true, Bool.not_not] using ih

def towerFamily (n : Nat) : Equations S N [K] := singleton (.plus (.fixed .one) (signedTower n))

theorem towerAccepted (n : Nat) : check (towerFamily (S := S) (N := N) (K := K) n) = true := by
  simpa only [check, towerFamily, singleton, cons, Inductive.Mutual.Lowering.allSlots,
    Template.checkVariance, Bool.true_and, Bool.and_true] using signedTowerPositive (S := S) (N := N) (K := K) n

theorem towerCompiled (n : Nat) : (compile (P := P) (G := G) (towerFamily (S := S) (N := N) (K := K) n)).isSome = true := by
  rw [compileSuccess, towerAccepted]

theorem oldRejectsSignedTower : Inductive.Mutual.Lowering.Deep.supported (signedTower (S := S) (N := N) (K := K) 1) = false := rfl

theorem towerConstructor (n : Nat) (h : History S N P G) :
    CutFree h [] (call (towerFamily (K := []) n) .here noArgs) := by
  apply introduce _ (towerAccepted n)
  exact Derives.plusR1 (m := .free) .oneR

def negative : Equations S N [K] := singleton (.lolli (.hole .here (identitySubstitution K)) (.fixed .one))

theorem negativeRejected : compile (P := P) (G := G) (negative (S := S) (N := N) (K := K)) = none := rfl

def badTail : Equations S N [K,K] :=
  cons (.fixed .one) (cons (.lolli (.hole .here (identitySubstitution K)) (.fixed .one))
    (fun {J} (i : Slot [] J) => nomatch i))

theorem badTailRejected : compile (P := P) (G := G) (badTail (S := S) (N := N) (K := K)) = none := rfl

def badNested : Equations S N [K] := singleton
  (.mu (.fixed (.mu (.lolli (.hole .here (identitySubstitution K)) (.recur (identitySubstitution K)))
    (identitySubstitution K))) (identitySubstitution K))

theorem badNestedRejected : compile (P := P) (G := G) (badNested (S := S) (N := N) (K := K)) = none := rfl

theorem heterogeneousCompiled (s : Ty S.arity) (allowed : List.Mem s N) :
    (compile (P := P) (G := G) (Inductive.Mutual.Lowering.Deep.heterogeneous s allowed).body).isSome = true := by
  rw [compileSuccess]
  exact systemAccepted _

theorem emptyCompiled : (compile (S := S) (N := N) (P := P) (G := G)
    (fun {J} (i : Slot [] J) => nomatch i)).isSome = true := rfl

/-- A genuine non-strict source definition wraps one atomic resource. -/
def owned : Equations S N [[]] := continuation Inductive.Kernel.token

def ownedInvariant : Replacement S N [[]] P [] :=
  Replacement.cons (closed Inductive.Kernel.token) (fun {J} (i : Slot [] J) => nomatch i)

theorem emptySubstitution (sigma : Substitution S [] []) :
    @Eq (Substitution S [] []) sigma (identitySubstitution []) := by
  funext s v
  cases v

theorem ownedBuild (h : History S N P []) : CutFree h [closed Inductive.Kernel.token] (call owned .here noArgs) := by
  apply introduce _ (continuationAccepted _)
  apply Derives.plusR1 (m := .free)
  change Derives _ _ _ (((closed Inductive.Kernel.token).substitute noArgs).replace _)
  rw [emptySubstitution noArgs, Formula.substituteIdentity, closedReplace]
  exact .id

theorem ownedEliminate (h : History S N P []) : CutFree h [call owned .here noArgs] (closed Inductive.Kernel.token) := by
  have steps : forall {J} (j : Slot [[]] J), CutFree (Binding.History.arguments J h)
      [((template (owned j)).substitute (formalArguments J [])).replace (ownedInvariant.mapTerms (captureArguments J []))]
      (ownedInvariant j) := by
    intro J j
    cases j with
    | here =>
      simp only [owned, continuation, singleton, cons, template]
      rw [emptySubstitution (formalArguments [] []), Formula.substituteIdentity]
      rw [emptySubstitution (captureArguments [] []), Replacement.mapTermsIdentity]
      simp only [Formula.replace, closedReplace, ownedInvariant, Replacement.cons, Formula.openArguments]
      rw [emptySubstitution (appendSubstitution (identitySubstitution []) Term.var), Formula.substituteIdentity]

      change CutFree h [Formula.plus (closed Inductive.Kernel.token)
        (.lolli (.lolli (closed Inductive.Kernel.token) (closed Inductive.Kernel.token)) (closed Inductive.Kernel.token))]
        (closed Inductive.Kernel.token)
      exact .plusL .id (.lolliL (Delta := []) (.lolliR .id) .id)
    | there j => exact nomatch j
  have proof := Source.induction owned ownedInvariant steps .here noArgs
  rw [openNil] at proof
  exact proof

theorem ownedNoDiscard : Not (Provable (S := S) (N := N) .empty [call owned .here noArgs] (.fixed .one)) := by
  intro p
  exact Family.Deep.Examples.noDiscard (.cut rfl ((ownedBuild .empty).ofCutFree .full) p)

theorem ownedNoDuplication : Not (Provable (S := S) (N := N) .empty [call owned .here noArgs]
    (.tensor (call owned .here noArgs) (call owned .here noArgs))) := by
  intro p
  exact Family.Deep.Examples.noDuplication (.cut rfl ((ownedBuild .empty).ofCutFree .full)
    (.cut rfl p (.tensorL (.tensorR ((ownedEliminate .empty).ofCutFree .full) ((ownedEliminate .empty).ofCutFree .full)))))

theorem ownedCut (h : History S N P []) : CutFree h [closed Inductive.Kernel.token] (closed Inductive.Kernel.token) :=
  cutElimination (.cut rfl ((ownedBuild h).ofCutFree .full) ((ownedEliminate h).ofCutFree .full))

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Examples
