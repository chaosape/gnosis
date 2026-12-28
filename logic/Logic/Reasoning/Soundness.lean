import Logic.Reasoning.Model
import Logic.Reasoning.Structure

/-! Soundness of the intuitionistic reasoning judgment R in independent
constant-domain Kripke models. The proof is by induction on derivations and
does not use R cut elimination or any specification-logic theorem. -/

namespace Logic.Reasoning

variable {S : Type} {signature : Signature S}

/-- A model, world and environment satisfy every reusable assumption. -/
abbrev Satisfies (model : KripkeModel S signature) {V : List S}
    (world : model.frame.World) (environment : Env model V)
    (hypotheses : List (Form signature V)) : Prop :=
  forall formula, List.Mem formula hypotheses ->
    Form.Forces model world environment formula

namespace Satisfies

variable {model : KripkeModel S signature} {V : List S}

theorem weaken_rename {sort : S}
    {world future : model.frame.World} (order : model.frame.le world future)
    {environment : Env model V} {hypotheses : List (Form signature V)}
    {value : model.Carrier sort}
    (satisfied : Satisfies model world environment hypotheses) :
    Satisfies model future (Env.extend environment value)
      (Form.renameList (Ren.weaken sort) hypotheses) := by
  intro formula member
  cases (Form.mem_renameList_iff (Ren.weaken sort) hypotheses formula).mp member with
  | intro source rest =>
      cases rest with
      | intro sourceMember equality =>
          rw [<- equality]
          exact (Form.forces_extend_rename_weaken future environment value source).mpr
            (Form.forces_mono source world future environment order
              (satisfied source sourceMember))

end Satisfies

namespace Derives

variable {V : List S}

/-- Every R derivation is sound in every independent Kripke model. Explicit
composition uses the two inductive premises directly. -/
theorem soundness {mode : RMode}
    {hypotheses : List (Form signature V)} {formula : Form signature V}
    (proof : Derives signature mode hypotheses formula) :
    forall (model : KripkeModel S signature) (world : model.frame.World)
      (environment : Env model V),
      Satisfies model world environment hypotheses ->
      Form.Forces model world environment formula := by
  induction proof with
  | hyp member =>
      intro model world environment satisfied
      exact satisfied _ member
  | falseElim premise ih =>
      intro model world environment satisfied
      exact False.elim (ih model world environment satisfied)
  | conjIntro left right leftIH rightIH =>
      intro model world environment satisfied
      exact And.intro (leftIH model world environment satisfied)
        (rightIH model world environment satisfied)
  | conjElimLeft premise ih =>
      intro model world environment satisfied
      exact (ih model world environment satisfied).1
  | conjElimRight premise ih =>
      intro model world environment satisfied
      exact (ih model world environment satisfied).2
  | impIntro premise ih =>
      intro model world environment satisfied future order antecedentHolds
      exact ih model future environment (by
        intro formula member
        cases member with
        | head _ => exact antecedentHolds
        | tail _ older =>
            exact Form.forces_mono formula world future environment order
              (satisfied formula older))
  | impElim function argument functionIH argumentIH =>
      intro model world environment satisfied
      exact functionIH model world environment satisfied world
        (model.frame.refl world) (argumentIH model world environment satisfied)
  | disjIntroLeft premise ih =>
      intro model world environment satisfied
      exact Or.inl (ih model world environment satisfied)
  | disjIntroRight premise ih =>
      intro model world environment satisfied
      exact Or.inr (ih model world environment satisfied)
  | disjElim premise left right premiseIH leftIH rightIH =>
      intro model world environment satisfied
      cases premiseIH model world environment satisfied with
      | inl leftHolds =>
          exact leftIH model world environment (by
            intro formula member
            cases member with
            | head _ => exact leftHolds
            | tail _ older => exact satisfied formula older)
      | inr rightHolds =>
          exact rightIH model world environment (by
            intro formula member
            cases member with
            | head _ => exact rightHolds
            | tail _ older => exact satisfied formula older)
  | allIntro sort body premise ih =>
      intro model world environment satisfied future order value
      exact ih model future (Env.extend environment value)
        (Satisfies.weaken_rename order satisfied)
  | allElim body term premise ih =>
      intro model world environment satisfied
      rw [Form.forces_open]
      exact ih model world environment satisfied world (model.frame.refl world)
        (Term.eval environment term)
  | exIntro body term premise ih =>
      intro model world environment satisfied
      exact Exists.intro (Term.eval environment term)
        ((Form.forces_open term world environment body).mp
          (ih model world environment satisfied))
  | exElim body target premise branch premiseIH branchIH =>
      intro model world environment satisfied
      cases premiseIH model world environment satisfied with
      | intro value bodyHolds =>
          exact (Form.forces_extend_rename_weaken world environment value target).mp
            (branchIH model world (Env.extend environment value) (by
              intro formula member
              cases member with
              | head _ => exact bodyHolds
              | tail _ older =>
                  exact (Satisfies.weaken_rename (model.frame.refl world) satisfied)
                    formula older))
  | eqRefl term =>
      intro model world environment _
      rfl
  | eqReplace equality slot premise equalityIH proofIH =>
      intro model world environment satisfied
      have equalityValues := equalityIH model world environment satisfied
      have slotHolds : Form.Forces model world
          (Env.extend environment (Term.eval environment _)) slot :=
        (Form.forces_open _ world environment slot).mp
          (proofIH model world environment satisfied)
      rw [equalityValues] at slotHolds
      exact (Form.forces_open _ world environment slot).mpr slotHolds
  | comp _ producer consumer producerIH consumerIH =>
      intro model world environment satisfied
      exact consumerIH model world environment (by
        intro formula member
        cases member with
        | head _ => exact producerIH model world environment satisfied
        | tail _ older => exact satisfied formula older)

end Derives

/-- The constant one-world model with unit carriers and universally true
relations. It is available for every many-sorted reasoning signature. -/
def unitKripkeModel (S : Type) (signature : Signature S) :
    KripkeModel S signature where
  frame :=
    { World := Unit
      le := fun _ _ => True
      refl := fun _ => trivial
      trans := fun _ _ => trivial }
  Carrier := fun _ => Unit
  functionInterpretation := fun _ _ => ()
  relationInterpretation := fun _ _ _ => True
  relation_monotone := by
    intro _ _ _ _ _ _
    trivial

/-- No closed reasoning derivation proves falsehood in either mode. -/
theorem consistent (mode : RMode)
    (proof : Derives signature mode
      ([] : List (Form signature [])) (.false (V := []))) : False := by
  let model := unitKripkeModel S signature
  let environment : Env model [] :=
    fun _ entry => by cases entry
  exact proof.soundness model () environment (by
    intro formula member
    cases member)

end Logic.Reasoning
