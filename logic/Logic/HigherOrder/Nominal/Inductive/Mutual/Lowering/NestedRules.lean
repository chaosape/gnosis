import Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedSyntax
import Logic.HigherOrder.Nominal.Inductive.Mutual.Nested.Application

namespace Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedRoot
open Kernel.Predicate (Slot)
open Nested
open Equational
open Quantified (identitySubstitution)
variable {S : Signature} {N K J : List (Ty S.arity)}

/-- Equality of instantiated bodies gives a cut-free implication of their
    actual fixed points, using the target family as a simultaneous invariant. -/
theorem equalFamily {P} (b c : Family S N P)
    (same : forall (inv : Assignment S N P) {L} (i : Slot P L), (b i).fill inv = (c i).fill inv) :
    Entails (definition b) (definition c) := by
  intro L i
  have steps : forall {H} (j : Slot P H), CutFree (parameterWorld H) [(b j).fill (definition c)] (definition c j) := by
    intro H j
    rw [same]
    exact foldFormal c j
  simpa only [substituteFormulaIdentity, definition] using
    Mutual.induction b i (parameterWorld L) (identitySubstitution L) steps

theorem innerToSource (b : Kernel.Predicate.Definition S N [K] J J) (h : acceptedBody b = true)
    (args : Substitution S J K) (rho : Assignment S N [K]) :
    CutFree (parameterWorld K)
      [substituteFormula args (inner (P := [K]) (Q := [J]) (joint b h args) rho .here)]
      (Template.instantiate rho (.mu b args)) :=
  instantiateProof (equalFamily _ _ (fun inv {_L} i => capturedFill b h args rho inv i) .here) _ args

theorem sourceToInner (b : Kernel.Predicate.Definition S N [K] J J) (h : acceptedBody b = true)
    (args : Substitution S J K) (rho : Assignment S N [K]) :
    CutFree (parameterWorld K) [Template.instantiate rho (.mu b args)]
      (substituteFormula args (inner (P := [K]) (Q := [J]) (joint b h args) rho .here)) :=
  instantiateProof (equalFamily _ _ (fun inv {_L} i => (capturedFill b h args rho inv i).symm) .here) _ args

theorem sourceFold (b : Kernel.Predicate.Definition S N [K] J J) (h : acceptedBody b = true)
    (args : Substitution S J K) :
    CutFree (parameterWorld K)
      [Template.instantiate (outer (P := [K]) (Q := [J]) (joint b h args)) (.mu b args)] (result b h args) := by
  have fold := outerFold (P := [K]) (Q := [J]) (joint b h args) .here
  exact compose (sourceToInner b h args _) fold

theorem sourceUnfold (b : Kernel.Predicate.Definition S N [K] J J) (h : acceptedBody b = true)
    (args : Substitution S J K) :
    CutFree (parameterWorld K) [result b h args]
      (Template.instantiate (outer (P := [K]) (Q := [J]) (joint b h args)) (.mu b args)) := by
  have unfolds := outerUnfold (P := [K]) (Q := [J]) (joint b h args) .here
  exact compose unfolds (innerToSource b h args _)

/-- Induction uses the source nested body, evaluated at the proposed outer
    invariant. The inner induction premises are discharged by the translation. -/
theorem sourceInduction (b : Kernel.Predicate.Definition S N [K] J J) (h : acceptedBody b = true)
    (args : Substitution S J K) (inv : Formula S N K)
    (step : CutFree (parameterWorld K) [Template.instantiate (Single.singleAssignment inv) (.mu b args)] inv) :
    CutFree (parameterWorld K) [result b h args] inv := by
  have steps : forall {L} (i : Slot [K] L), CutFree (parameterWorld L)
      [((joint b h args) (Slots.left [J] i)).fill
        (Slots.join (Single.singleAssignment inv) (inner (P := [K]) (Q := [J]) (joint b h args) (Single.singleAssignment inv)))]
      (Single.singleAssignment inv i) := by
    intro L i
    cases i with
    | here =>
      change CutFree (parameterWorld K) [substituteFormula args (inner (P := [K]) (Q := [J]) (joint b h args) (Single.singleAssignment inv) .here)] inv
      exact compose (innerToSource b h args _) step
    | there j => nomatch j
  exact outerInduction (P := [K]) (Q := [J]) (joint b h args) (Single.singleAssignment inv) steps .here

/-- Principal theorem use preserves all producer and residual resources.
    Source invariant proofs and clients may contain cuts. -/
theorem applyResult (b : Kernel.Predicate.Definition S N [K] J J) (h : acceptedBody b = true)
    (args : Substitution S J K) (inv : Formula S N K) {G l m n} {w : World S N G}
    (actual : Substitution S K G) {gamma delta c}
    (producer : Derives l w gamma (substituteFormula actual (result b h args)))
    (step : Derives m (parameterWorld K) [Template.instantiate (Single.singleAssignment inv) (.mu b args)] inv)
    (client : Derives n w (substituteFormula actual inv :: delta) c) : CutFree w (gamma ++ delta) c := by
  have use := instantiateProof (sourceInduction b h args inv (eliminateCuts step)) w actual
  have value : CutFree w gamma (substituteFormula actual inv) := by
    simpa only [List.append_nil] using cutAdmissible (d := []) (eliminateCuts producer) use
  exact cutAdmissible value (eliminateCuts client)

end Logic.HigherOrder.Nominal.Inductive.Mutual.Lowering.NestedRoot
