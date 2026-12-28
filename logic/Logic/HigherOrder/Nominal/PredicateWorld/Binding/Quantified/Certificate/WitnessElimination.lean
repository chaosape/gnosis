import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.WitnessRun

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
variable {S : Signature} {N : List (Ty S.arity)}

/-- Postorder elimination on the original certificate. Each child has
    already returned a checked cut-free tree when its parent is rebuilt.
    Only a cut node invokes join. No resulting proof is passed back into
    the structural recursion. -/
def eliminate (ready : Ready S N) {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (ok : p.check = true) : CutFreeTree h g c := by
  match p with
  | .id => exact .mk (.id) (.intro ok rfl)
  | .oneR => exact .mk (.oneR) (.intro ok rfl)
  | .topR => exact .mk (.topR) (.intro ok rfl)
  | .zeroL => exact .mk (.zeroL) (.intro ok rfl)
  | .facts e => exact .mk (.facts e) (.intro ok rfl)
  | .absurdFacts e => exact .mk (.absurdFacts e) (.intro ok rfl)
  | .oneL p =>
    let child := eliminate ready p ok
    exact .mk (.oneL child.val) child.property
  | .tensorL p =>
    let child := eliminate ready p ok
    exact .mk (.tensorL child.val) child.property
  | .lolliR p =>
    let child := eliminate ready p ok
    exact .mk (.lolliR child.val) child.property
  | .withL1 p =>
    let child := eliminate ready p ok
    exact .mk (.withL1 child.val) child.property
  | .withL2 p =>
    let child := eliminate ready p ok
    exact .mk (.withL2 child.val) child.property
  | .plusR1 p =>
    let child := eliminate ready p ok
    exact .mk (.plusR1 child.val) child.property
  | .plusR2 p =>
    let child := eliminate ready p ok
    exact .mk (.plusR2 child.val) child.property
  | .derelict p =>
    let child := eliminate ready p ok
    exact .mk (.derelict child.val) child.property
  | .weaken p =>
    let child := eliminate ready p ok
    exact .mk (.weaken child.val) child.property
  | .contract p =>
    let child := eliminate ready p ok
    exact .mk (.contract child.val) child.property
  | .allR p =>
    let child := eliminate ready p ok
    exact .mk (.allR child.val) child.property
  | .exL p =>
    let child := eliminate ready p ok
    exact .mk (.exL child.val) child.property
  | .allPredR p =>
    let child := eliminate ready p ok
    exact .mk (.allPredR child.val) child.property
  | .exPredL p =>
    let child := eliminate ready p ok
    exact .mk (.exPredL child.val) child.property
  | .blockR p =>
    let child := eliminate ready p ok
    exact .mk (.blockR child.val) child.property
  | .blockL p =>
    let child := eliminate ready p ok
    exact .mk (.blockL child.val) child.property
  | .exchange e p =>
    let child := eliminate ready p ok
    exact .mk (.exchange e child.val) child.property
  | .allL t p =>
    let child := eliminate ready p ok
    exact .mk (.allL t child.val) child.property
  | .exR t p =>
    let child := eliminate ready p ok
    exact .mk (.exR t child.val) child.property
  | .allPredL t p =>
    let child := eliminate ready p ok
    exact .mk (.allPredL t child.val) child.property
  | .exPredR t p =>
    let child := eliminate ready p ok
    exact .mk (.exPredR t child.val) child.property
  | .factL f p =>
    let child := eliminate ready p ok
    exact .mk (.factL f child.val) child.property
  | .contractFact f p =>
    let child := eliminate ready p ok
    exact .mk (.contractFact f child.val) child.property
  | .promote p =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    let child := eliminate ready p ok.2
    exact .mk (.promote child.val) (.intro
      (Bool.and_eq_true _ _ |>.mpr (.intro ok.1 child.property.1)) child.property.2)
  | .factR e p =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    let child := eliminate ready p ok.2
    exact .mk (.factR e child.val) (.intro
      (Bool.and_eq_true _ _ |>.mpr (.intro ok.1 child.property.1)) child.property.2)
  | .rewrite e p =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    let child := eliminate ready p ok.2
    exact .mk (.rewrite e child.val) (.intro
      (Bool.and_eq_true _ _ |>.mpr (.intro ok.1 child.property.1)) child.property.2)
  | .tensorR p q =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    let left := eliminate ready p ok.1
    let right := eliminate ready q ok.2
    exact .mk (.tensorR left.val right.val) (by
      simp only [Tree.check, Tree.hasCut, left.property.1, left.property.2,
        right.property.1, right.property.2, Bool.and_self, Bool.or_self, and_self])
  | .lolliL p q =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    let left := eliminate ready p ok.1
    let right := eliminate ready q ok.2
    exact .mk (.lolliL left.val right.val) (by
      simp only [Tree.check, Tree.hasCut, left.property.1, left.property.2,
        right.property.1, right.property.2, Bool.and_self, Bool.or_self, and_self])
  | .withR p q =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    let left := eliminate ready p ok.1
    let right := eliminate ready q ok.2
    exact .mk (.withR left.val right.val) (by
      simp only [Tree.check, Tree.hasCut, left.property.1, left.property.2,
        right.property.1, right.property.2, Bool.and_self, Bool.or_self, and_self])
  | .plusL p q =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    let left := eliminate ready p ok.1
    let right := eliminate ready q ok.2
    exact .mk (.plusL left.val right.val) (by
      simp only [Tree.check, Tree.hasCut, left.property.1, left.property.2,
        right.property.1, right.property.2, Bool.and_self, Bool.or_self, and_self])
  | .cut p q =>
    simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true] at ok
    exact join ready (eliminate ready p ok.1) (eliminate ready q ok.2)
termination_by structural p

theorem eliminateCorrect (ready : Ready S N) {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (ok : p.check = true) :
    (eliminate ready p ok).val.check = true /\ (eliminate ready p ok).val.hasCut = false :=
  (eliminate ready p ok).property

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
