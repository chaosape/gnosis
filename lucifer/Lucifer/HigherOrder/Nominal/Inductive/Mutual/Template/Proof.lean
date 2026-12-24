import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template.Syntax
import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Nested.Rules

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template
open Kernel.Predicate (Slot)
open Equational
open Scoped (freshTerm)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

mutual
  def Related {G} (a : Kernel.Predicate.Template S N P G) (rho eta : Assignment S N P) : Prop :=
    match a with
    | .hole i _ => CutFree (parameterWorld _) [rho i] (eta i)
    | .fixed _ => True
    | .tensor a b | .conj a b | .plus a b => Related a rho eta /\ Related b rho eta
    | .lolli a b => Related a eta rho /\ Related b rho eta
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => Related a rho eta
    | .mu b _ => BodyRelated b rho eta
  def BodyRelated {K G} (b : Kernel.Predicate.Definition S N P K G) (rho eta : Assignment S N P) : Prop :=
    match b with
    | .recur _ => True
    | .fixed a => Related a rho eta
    | .tensor a b | .conj a b | .plus a b => BodyRelated a rho eta /\ BodyRelated b rho eta
    | .lolli a b => Related a eta rho /\ BodyRelated b rho eta
    | .bang a | .all _ a | .ex _ a | .nabla _ _ a => BodyRelated a rho eta
end

/- Transport under arbitrary formula-valued parameters. Implication reverses
   domains. Local induction uses its target definition as an invariant, then
   composes body transport with target fold using established admissible cut. -/
mutual
  theorem mapProof {G} (a : Kernel.Predicate.Template S N P G) {rho eta : Assignment S N P}
      (rel : Related a rho eta) (w : World S N G) : CutFree w [instantiate rho a] (instantiate eta a) := by
    match a with
    | .hole i args => exact instantiateProof rel w args
    | .fixed _ => exact .id
    | .tensor a b => exact .tensorL (.tensorR (mapProof a rel.1 w) (mapProof b rel.2 w))
    | .conj a b => exact .withR (.withL1 (mapProof a rel.1 w)) (.withL2 (mapProof b rel.2 w))
    | .plus a b => exact .plusL (.plusR1 (mapProof a rel.1 w)) (.plusR2 (mapProof b rel.2 w))
    | .lolli a b =>
      apply Derives.lolliR
      apply Derives.exchange (.swap _ _ _)
      exact .lolliL (Delta := []) (mapProof a rel.1 w) (mapProof b rel.2 w)
    | .bang a =>
      apply Derives.promote
      . intro b mem
        cases mem with
        | head => exact .intro _ rfl
        | tail _ no => cases no
      . exact .derelict (mapProof a rel w)
    | .all s a =>
      apply Derives.allR
      apply Derives.allL (t := freshTerm s)
      simpa only [instantiate, weakenContext, List.map_cons, List.map_nil, weakenFormula,
        substituteFormula, FormulaEqual.openAtVariable] using mapProof a rel (w.ordinary s)
    | .ex s a =>
      apply Derives.exL
      apply Derives.exR (t := freshTerm s)
      change CutFree (w.ordinary s) [Mutual.instantiate s (freshTerm s) (weakenFormula s (instantiate rho a))]
        (Mutual.instantiate s (freshTerm s) (substituteFormula (Quantified.liftSubstitution s (Quantified.weakeningSubstitution s)) (instantiate eta a)))
      rw [FormulaEqual.openAtVariable]
      simp only [Mutual.instantiate, instantiateWeakenFormula]
      exact mapProof a rel (w.ordinary s)
    | .nabla s allowed a => exact .generic (Gamma := []) (mapProof a rel (w.fresh s allowed))
    | .mu b args =>
      let target := definition (Single.singleFamily (instantiateBody eta b)) .here
      have step := bodyMapProof b rel (p := target) (q := target) .id (parameterWorld _)
      have folded := foldFormal (Single.singleFamily (instantiateBody eta b)) .here
      rw [<- Single.singleDefinition] at folded
      have result := Nested.compose step folded
      apply Derives.muL (I := Single.singleAssignment target) _ (fun _ => .refl _) .id
      intro J j
      cases j with
      | here => exact result
      | there j => nomatch j
  theorem bodyMapProof {K G} (b : Kernel.Predicate.Definition S N P K G) {rho eta : Assignment S N P}
      (rel : BodyRelated b rho eta) {p q : Formula S N K}
      (pq : CutFree (parameterWorld K) [p] q) (w : World S N G) :
      CutFree w [(instantiateBody rho b).fill (Single.singleAssignment p)]
        ((instantiateBody eta b).fill (Single.singleAssignment q)) := by
    match b with
    | .recur args => exact instantiateProof pq w args
    | .fixed a => exact mapProof a rel w
    | .tensor a b => exact .tensorL (.tensorR (bodyMapProof a rel.1 pq w) (bodyMapProof b rel.2 pq w))
    | .conj a b => exact .withR (.withL1 (bodyMapProof a rel.1 pq w)) (.withL2 (bodyMapProof b rel.2 pq w))
    | .plus a b => exact .plusL (.plusR1 (bodyMapProof a rel.1 pq w)) (.plusR2 (bodyMapProof b rel.2 pq w))
    | .lolli a b =>
      apply Derives.lolliR
      apply Derives.exchange (.swap _ _ _)
      exact .lolliL (Delta := []) (mapProof a rel.1 w) (bodyMapProof b rel.2 pq w)
    | .bang a =>
      apply Derives.promote
      . intro b mem
        cases mem with
        | head => exact .intro _ rfl
        | tail _ no => cases no
      . exact .derelict (bodyMapProof a rel pq w)
    | .all s a =>
      apply Derives.allR
      apply Derives.allL (t := freshTerm s)
      simpa only [instantiateBody, Body.fill, weakenContext, List.map_cons, List.map_nil, weakenFormula,
        substituteFormula, FormulaEqual.openAtVariable] using bodyMapProof a rel pq (w.ordinary s)
    | .ex s a =>
      apply Derives.exL
      apply Derives.exR (t := freshTerm s)
      change CutFree (w.ordinary s)
        [Mutual.instantiate s (freshTerm s) (weakenFormula s ((instantiateBody rho a).fill (Single.singleAssignment p)))]
        (Mutual.instantiate s (freshTerm s) (substituteFormula (Quantified.liftSubstitution s (Quantified.weakeningSubstitution s))
          ((instantiateBody eta a).fill (Single.singleAssignment q))))
      rw [FormulaEqual.openAtVariable]
      simp only [Mutual.instantiate, instantiateWeakenFormula]
      exact bodyMapProof a rel pq (w.ordinary s)
    | .nabla s allowed a => exact .generic (Gamma := []) (bodyMapProof a rel pq (w.fresh s allowed))
end

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template
