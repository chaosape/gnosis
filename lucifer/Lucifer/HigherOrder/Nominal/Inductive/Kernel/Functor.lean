import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Transport

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel
open Equational
open Scoped (freshTerm)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Positive bodies transport a uniform invariant proof using one input
    occurrence. The invariant may itself contain nested fixed points. -/
theorem Body.mapProof {K G} (a : Body S N K G) {p q : Formula S N K}
    (pq : CutFree (parameterWorld K) [p] q) (w : World S N G) : CutFree w [a.fill p] (a.fill q) := by
  match a with
  | .recur args => exact instantiateProof pq w args
  | .fixed a => exact .id
  | .tensor a b => exact .tensorL (.tensorR (a.mapProof pq w) (b.mapProof pq w))
  | .conj a b => exact .withR (.withL1 (a.mapProof pq w)) (.withL2 (b.mapProof pq w))
  | .plus a b => exact .plusL (.plusR1 (a.mapProof pq w)) (.plusR2 (b.mapProof pq w))
  | .lolli a b =>
    apply Derives.lolliR
    apply Derives.exchange (.swap _ _ _)
    exact .lolliL (Delta := []) .id (b.mapProof pq w)
  | .bang a =>
    apply Derives.promote
    . intro b mem
      cases mem with
      | head => exact .intro _ rfl
      | tail _ no => cases no
    . exact .derelict (a.mapProof pq w)
  | .all s a =>
    apply Derives.allR
    apply Derives.allL (t := freshTerm s)
    simpa only [Body.fill, weakenContext, List.map_cons, List.map_nil, weakenFormula,
      substituteFormula, FormulaEqual.openAtVariable] using a.mapProof pq (w.ordinary s)
  | .ex s a =>
    apply Derives.exL
    apply Derives.exR (t := freshTerm s)
    change CutFree (w.ordinary s) [instantiate s (freshTerm s) (weakenFormula s (a.fill p))]
      (instantiate s (freshTerm s) (substituteFormula (Quantified.liftSubstitution s (Quantified.weakeningSubstitution s)) (a.fill q)))
    rw [FormulaEqual.openAtVariable]
    rw [show instantiate s (freshTerm s) (weakenFormula s (a.fill p)) = a.fill p from instantiateWeakenFormula s _ _]
    exact a.mapProof pq (w.ordinary s)
  | .nabla s allowed a => exact .generic (Gamma := []) (a.mapProof pq (w.fresh s allowed))
termination_by structural a

/-- Both fold and unfold are derived in the object calculus. -/
theorem fold {K G} (b : Body S N K K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args (b.fill (definition b))] (.mu b args) := .muR .id

theorem unfold {K G} (b : Body S N K K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [.mu b args] (substituteFormula args (b.fill (definition b))) :=
  .muL (b.mapProof (foldFormal b) (parameterWorld K)) (fun _ => .refl _) .id

theorem induction {K G} (b : Body S N K K) (w : World S N G) (args : Substitution S K G)
    {i : Formula S N K} (step : CutFree (parameterWorld K) [b.fill i] i) :
    CutFree w [.mu b args] (substituteFormula args i) := .muL step (fun _ => .refl _) .id

end Lucifer.HigherOrder.Nominal.Inductive.Kernel
