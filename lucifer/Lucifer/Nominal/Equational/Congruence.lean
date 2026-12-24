import Lucifer.Nominal.Equational.Cut

namespace Lucifer.Nominal.Equational
open FirstOrder Scoped Constraints.Theory
variable {N : List Ty}

def SubstitutionsEqual {G H} (w : World N H) (sigma tau : Substitution G H) : Prop :=
  forall s i typed, w.Proves (.equal (sigma s i typed) (tau s i typed))

theorem termCongruence {G H s} {w : World N H} {sigma tau : Substitution G H}
    (related : SubstitutionsEqual w sigma tau) (t : Term G s) :
    w.Proves (.equal (substitute sigma t) (substitute tau t)) := by
  induction t with
  | var i typed => exact related _ i typed
  | apply f args ih => exact .congr f ih

theorem liftEquality {G H} {w : World N H} {sigma tau : Substitution G H}
    (related : SubstitutionsEqual w sigma tau) (s : Ty) (v : World N (s :: H))
    (raise : forall f, w.Proves f -> v.Proves (f.substitute (weakeningSubstitution s))) :
    SubstitutionsEqual v (liftSubstitution s sigma) (liftSubstitution s tau) := by
  intro ty i typed
  cases i using Fin.cases with
  | zero => cases typed; exact .refl _
  | succ i =>
    change v.Proves (.equal (weaken s (sigma ty i typed)) (weaken s (tau ty i typed)))
    simpa only [Fact.substitute, substituteByWeakening] using
      raise (.equal (sigma ty i typed) (tau ty i typed)) (related ty i typed)

theorem openAtVariable {G} (s : Ty) (A : Scoped.Formula N (s :: G)) :
    Scoped.instantiate s (freshTerm s)
      (Scoped.substituteFormula (liftSubstitution s (weakeningSubstitution s)) A) = A := by
  unfold Scoped.instantiate
  rw [Scoped.substituteFormulaComposition]
  have eq : composeSubstitution (liftSubstitution s (weakeningSubstitution s))
      (instantiateSubstitution s (freshTerm s)) = identitySubstitution (s :: G) := by
    funext ty i h
    cases i using Fin.cases with
    | zero =>
      cases h
      change substitute (instantiateSubstitution s (freshTerm s))
        (liftSubstitution s (weakeningSubstitution s) s 0 rfl) = freshTerm s
      rw [liftSubstitutionZero]
      exact instantiateSubstitutionZero s (freshTerm s)
    | succ i =>
      change substitute (instantiateSubstitution s (freshTerm s))
        (weaken s (weakeningSubstitution s ty i h)) = _
      exact instantiateWeakenTerm s _ _
  rw [eq, Scoped.substituteFormulaIdentity]

/-- A formula respects every pointwise equality between its substitutions.
    Both substitutions are arbitrary typed maps; equality evidence lives in
    the target world's explicit side theory. -/
theorem formulaCongruence {G} (A : Scoped.Formula N G) :
    forall {H} (w : World N H) (sigma tau : Substitution G H), SubstitutionsEqual w sigma tau ->
      CutFree w [Scoped.substituteFormula sigma A] (Scoped.substituteFormula tau A) := by
  induction A with
  | atom p args => intro H w sigma tau related; exact .atomEq (fun i => termCongruence related (args i))
  | equal t u =>
    intro H w sigma tau related
    apply Derives.testL (.equal (substitute sigma t) (substitute sigma u))
    apply Derives.equalR (Gamma := [])
    . exact .trans (.symm ((termCongruence related t).weaken (fun _ mem => .tail _ mem)))
        (.trans (.hyp (.head _)) ((termCongruence related u).weaken (fun _ mem => .tail _ mem)))
    . exact .oneR
  | fresh s allowed n v =>
    intro H w sigma tau related
    apply Derives.testL (.fresh allowed (substitute sigma n) (substitute sigma v))
    apply Derives.freshR (Gamma := [])
    . exact .freshCongr ((termCongruence related n).weaken (fun _ mem => .tail _ mem))
        ((termCongruence related v).weaken (fun _ mem => .tail _ mem)) (.hyp (.head _))
    . exact .oneR
  | one => intro H w sigma tau related; exact .id
  | tensor A B ih jh =>
    intro H w sigma tau related
    exact .tensorL (.tensorR (Gamma := [Scoped.substituteFormula sigma A])
      (Delta := [Scoped.substituteFormula sigma B]) (ih w sigma tau related) (jh w sigma tau related))
  | lolli A B ih jh =>
    intro H w sigma tau related
    apply Derives.lolliR
    apply Derives.exchange (.swap _ _ _)
    exact .lolliL (Delta := []) (ih w tau sigma (fun s i h => .symm (related s i h))) (jh w sigma tau related)
  | conj A B ih jh =>
    intro H w sigma tau related
    exact .withR (.withL1 (ih w sigma tau related)) (.withL2 (jh w sigma tau related))
  | plus A B ih jh =>
    intro H w sigma tau related
    exact .plusL (.plusR1 (ih w sigma tau related)) (.plusR2 (jh w sigma tau related))
  | top => intro H w sigma tau related; exact .topR
  | zero => intro H w sigma tau related; exact .zeroL
  | bang A ih =>
    intro H w sigma tau related
    apply Derives.promote
    . intro B mem
      cases mem with
      | head => exact .intro _ rfl
      | tail _ no => cases no
    . exact .derelict (ih w sigma tau related)
  | all s A ih =>
    intro H w sigma tau related
    apply Derives.allR
    have body := ih (w.ordinary s) (liftSubstitution s sigma) (liftSubstitution s tau)
      (liftEquality related s _ (fun f p => (World.Map.dropOrdinary s w).transport p))
    apply Derives.allL (t := freshTerm s)
    simpa only [Scoped.weakenContext, List.map_cons, List.map_nil, Scoped.weakenFormula,
      Scoped.substituteFormula, openAtVariable] using body
  | ex s A ih =>
    intro H w sigma tau related
    apply Derives.exL
    have body := ih (w.ordinary s) (liftSubstitution s sigma) (liftSubstitution s tau)
      (liftEquality related s _ (fun f p => (World.Map.dropOrdinary s w).transport p))
    apply Derives.exR (t := freshTerm s)
    rw [show Scoped.instantiate s (freshTerm s)
      (Scoped.weakenFormula s (Scoped.substituteFormula (liftSubstitution s sigma) A)) =
      Scoped.substituteFormula (liftSubstitution s sigma) A from Scoped.instantiateWeakenFormula s _ _]
    simpa only [Scoped.weakenContext, List.map_nil, openAtVariable] using body
  | nabla s allowed A ih =>
    intro H w sigma tau related
    exact .generic (Gamma := []) (ih (w.fresh s allowed) (liftSubstitution s sigma) (liftSubstitution s tau)
      (liftEquality related s _ (fun f p => (World.Map.dropFresh s allowed w).transport p)))

theorem instanceCongruence {G s} (w : World N G) {t u : Term G s}
    (eq : w.Proves (.equal t u)) (A : Scoped.Formula N (s :: G)) :
    CutFree w [Scoped.instantiate s t A] (Scoped.instantiate s u A) := by
  apply formulaCongruence A w (instantiateSubstitution s t) (instantiateSubstitution s u)
  intro ty i typed
  cases i using Fin.cases with
  | zero => cases typed; exact eq
  | succ i =>
    rw [instantiateSubstitutionSucc s t i typed, instantiateSubstitutionSucc s u i typed]
    exact .refl _

/-- Full typed Leibniz transport is a derived, cut-free rule, not an axiom
    or a semantic-validity inference. It preserves the transported resource. -/
theorem equalityTransport {G s} (w : World N G) (t u : Term G s) (A : Scoped.Formula N (s :: G)) :
    CutFree w [.equal t u, Scoped.instantiate s t A] (Scoped.instantiate s u A) :=
  .testL (.equal t u) (instanceCongruence (w.assume (.equal t u)) (.hyp (.head _)) A)

end Lucifer.Nominal.Equational
