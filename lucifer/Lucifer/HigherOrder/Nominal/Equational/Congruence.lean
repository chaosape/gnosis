import Lucifer.HigherOrder.Nominal.Equational.Derivation
import Lucifer.HigherOrder.Nominal.Equational.TermCongruence

namespace Lucifer.HigherOrder.Nominal.Equational
open Scoped
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution
  weakeningSubstitution instantiateSubstitution substitute substituteByWeakening)
variable {S : Signature} {N : List (Ty S.arity)}

def SubstitutionsEqual {G H} (w : World S N H) (sigma tau : Substitution S G H) : Prop :=
  forall {s} (v : Var G s), w.Proves (.equal (sigma v) (tau v))

theorem termCongruence {G H s} {w : World S N H} {sigma tau : Substitution S G H}
    (related : SubstitutionsEqual w sigma tau) (t : Term S G s) :
    w.Proves (.equal (substitute sigma t) (substitute tau t)) := Entails.termSubstitution sigma tau t related

theorem liftEquality {G H} {w : World S N H} {sigma tau : Substitution S G H}
    (related : SubstitutionsEqual w sigma tau) (s : (Ty S.arity)) (v : World S N (s :: H))
    (raise : forall f, w.Proves f -> v.Proves (f.substitute (weakeningSubstitution s))) :
    SubstitutionsEqual v (liftSubstitution s sigma) (liftSubstitution s tau) := by
  intro ty v
  cases v with
  | here => exact .refl _
  | there v =>
    simpa only [Fact.substitute, substituteByWeakening, liftSubstitution, Substitution.lift] using
      raise (.equal (sigma v) (tau v)) (related v)

theorem openAtVariable {G} (s : (Ty S.arity)) (A : Scoped.Formula S N (s :: G)) :
    Scoped.instantiate s (freshTerm s)
      (Scoped.substituteFormula (liftSubstitution s (weakeningSubstitution s)) A) = A := by
  unfold Scoped.instantiate
  rw [Scoped.substituteFormulaComposition]
  have eq : (composeSubstitution (liftSubstitution s (weakeningSubstitution s))
      (instantiateSubstitution s (freshTerm s)) : Substitution S (s :: G) (s :: G)) =
      (identitySubstitution (s :: G) : Substitution S (s :: G) (s :: G)) := by
    funext ty v
    cases v <;> rfl
  rw [eq, Scoped.substituteFormulaIdentity]

/-- A formula respects every pointwise equality between its substitutions.
    Both substitutions are arbitrary typed maps; equality evidence lives in
    the target world's explicit side theory. -/
theorem formulaCongruence {G} (A : Scoped.Formula S N G) :
    forall {H} (w : World S N H) (sigma tau : Substitution S G H), SubstitutionsEqual w sigma tau ->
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
    exact .lolliL (Delta := []) (ih w tau sigma (fun v => .symm (related v))) (jh w sigma tau related)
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

theorem instanceCongruence {G s} (w : World S N G) {t u : Term S G s}
    (eq : w.Proves (.equal t u)) (A : Scoped.Formula S N (s :: G)) :
    CutFree w [Scoped.instantiate s t A] (Scoped.instantiate s u A) := by
  apply formulaCongruence A w (instantiateSubstitution s t) (instantiateSubstitution s u)
  intro ty v
  cases v with
  | here => exact eq
  | there v => exact .refl _

/-- Full typed Leibniz transport is a derived, cut-free rule, not an axiom
    or a semantic-validity inference. It preserves the transported resource. -/
theorem equalityTransport {G s} (w : World S N G) (t u : Term S G s) (A : Scoped.Formula S N (s :: G)) :
    CutFree w [.equal t u, Scoped.instantiate s t A] (Scoped.instantiate s u A) :=
  .testL (.equal t u) (instanceCongruence (w.assume (.equal t u)) (.hyp (.head _)) A)

end Lucifer.HigherOrder.Nominal.Equational
