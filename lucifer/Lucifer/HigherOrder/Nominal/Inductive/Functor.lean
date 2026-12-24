import Lucifer.HigherOrder.Nominal.Equational.Cut
import Lucifer.HigherOrder.Nominal.Inductive.Parameters
import Lucifer.HigherOrder.Nominal.Inductive.Syntax
import Lucifer.HigherOrder.Nominal.Equational.Congruence

namespace Lucifer.HigherOrder.Nominal.Inductive
open Equational Scoped
variable {S : Signature} {N K G : List (Ty S.arity)}

/-- Uniform predicate implication supplies exactly one input occurrence.
    No ambient linear assumptions are available for repeated recursive calls. -/
def Entails (P Q : Scoped.Formula S N K) : Prop :=
  Equational.CutFree (parameterWorld K) [P] Q

/-- Positive functoriality is a construction of cut-free proofs. Ordinary
    and generic binders use their own world extensions; neither requires
    nominal declarations to be retracted to arbitrary ordinary terms. -/
theorem Body.mapProof (A : Body S N K G) {P Q : Scoped.Formula S N K} (pq : Entails P Q)
    (w : World S N G) : Equational.CutFree w [A.fill P] (A.fill Q) := by
  induction A with
  | recur args => exact instantiateProof pq w args
  | fixed A => exact .id
  | tensor A B ih jh =>
    exact .tensorL (.tensorR (Gamma := [A.fill P]) (Delta := [B.fill P]) (ih w) (jh w))
  | conj A B ih jh => exact .withR (.withL1 (ih w)) (.withL2 (jh w))
  | plus A B ih jh => exact .plusL (.plusR1 (ih w)) (.plusR2 (jh w))
  | lolli A B ih =>
    apply Equational.Derives.lolliR
    apply Equational.Derives.exchange (.swap _ _ _)
    exact .lolliL (Gamma := [A]) (Delta := []) .id (ih w)
  | bang A ih =>
    apply Equational.Derives.promote
    . intro B mem
      cases mem with
      | head => exact .intro _ rfl
      | tail _ no => cases no
    . exact .derelict (ih w)
  | all s A ih =>
    apply Equational.Derives.allR
    apply Equational.Derives.allL (t := freshTerm s)
    simpa only [Body.fill, Scoped.weakenContext, List.map_cons, List.map_nil,
      Scoped.weakenFormula, Scoped.substituteFormula, openAtVariable] using ih (w.ordinary s)
  | ex s A ih =>
    apply Equational.Derives.exL
    apply Equational.Derives.exR (t := freshTerm s)
    change Equational.CutFree (w.ordinary s)
      [Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s (A.fill P))]
      (Scoped.instantiate s (freshTerm s)
        (Scoped.substituteFormula (Quantified.liftSubstitution s (Quantified.weakeningSubstitution s)) (A.fill Q)))
    rw [openAtVariable]
    rw [show Scoped.instantiate s (freshTerm s) (Scoped.weakenFormula s (A.fill P)) = A.fill P from
      Scoped.instantiateWeakenFormula s (freshTerm s) (A.fill P)]
    exact ih (w.ordinary s)
  | nabla s allowed A ih => exact .generic (Gamma := []) (ih (w.fresh s allowed))

theorem Entails.refl (P : Scoped.Formula S N K) : Entails P P := .id

theorem Entails.trans {P Q R : Scoped.Formula S N K} (pq : Entails P Q) (qr : Entails Q R) : Entails P R := by
  simpa only [Entails, List.append_nil] using Equational.cutAdmissible pq qr

/-- A complete positive declaration at its formal argument context acts
    monotonically on syntactic predicates ordered by cut-free implication. -/
theorem Body.monotone (A : Body S N K K) {P Q : Scoped.Formula S N K} (pq : Entails P Q) :
    Entails (A.fill P) (A.fill Q) := A.mapProof pq (parameterWorld K)

end Lucifer.HigherOrder.Nominal.Inductive
