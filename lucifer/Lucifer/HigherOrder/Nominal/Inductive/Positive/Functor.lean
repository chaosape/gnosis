import Lucifer.HigherOrder.Nominal.Inductive.Positive.Transport

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Equational
open Kernel.Predicate (Slot)
open Scoped (freshTerm)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Signed patterns transport a uniform invariant proof in the indicated
    direction using one input
    occurrence. The invariant may itself contain nested fixed points. -/
theorem Pattern.mapProof {polarity P G} (a : Pattern S N P polarity G) {p q : Assignment S N P}
    (pq : forall {K} (i : Slot P K), if polarity then CutFree (parameterWorld K) [p i] (q i)
      else CutFree (parameterWorld K) [q i] (p i)) (w : World S N G) : CutFree w [a.fill p] (a.fill q) := by
  match a with
  | .recur i args => exact instantiateProof (pq i) w args
  | .fixed a => exact .id
  | .tensor a b => exact .tensorL (.tensorR (a.mapProof pq w) (b.mapProof pq w))
  | .conj a b => exact .withR (.withL1 (a.mapProof pq w)) (.withL2 (b.mapProof pq w))
  | .plus a b => exact .plusL (.plusR1 (a.mapProof pq w)) (.plusR2 (b.mapProof pq w))
  | .lolli a b =>
    apply Derives.lolliR
    apply Derives.exchange (.swap _ _ _)
    have reverse : forall {K} (i : Slot P K), if !polarity then CutFree (parameterWorld K) [q i] (p i)
        else CutFree (parameterWorld K) [p i] (q i) := by
      cases polarity <;> exact pq
    exact .lolliL (Delta := []) (a.mapProof reverse w) (b.mapProof pq w)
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
    simpa only [Pattern.fill, weakenContext, List.map_cons, List.map_nil, weakenFormula,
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

/-- Fold selects one coordinate; unfold uses simultaneous induction over the
    family of unfolded bodies. Both derivations are cut-free. -/
theorem fold {P K G} (b : Family S N P) (i : Slot P K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [substituteFormula args ((b i).fill (definition b))] (.mu b i args) := .muR .id

theorem unfold {P K G} (b : Family S N P) (i : Slot P K) (w : World S N G) (args : Substitution S K G) :
    CutFree w [.mu b i args] (substituteFormula args ((b i).fill (definition b))) :=
  .muL (fun j => (b j).mapProof (fun k => foldFormal b k) (parameterWorld _)) (fun _ => .refl _) .id

theorem induction {P K G} (b : Family S N P) (j : Slot P K) (w : World S N G) (args : Substitution S K G)
    {i : Assignment S N P} (step : forall {J} (k : Slot P J), CutFree (parameterWorld J) [(b k).fill i] (i k)) :
    CutFree w [.mu b j args] (substituteFormula args (i j)) := .muL step (fun _ => .refl _) .id

end Lucifer.HigherOrder.Nominal.Inductive.Positive
