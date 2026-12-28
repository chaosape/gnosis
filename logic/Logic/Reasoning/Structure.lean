import Logic.Reasoning.Derivation

/-! Structural operations on the intuitionistic reasoning judgment R.
Ordinary hypotheses are reusable, so context transport is inclusion of
hypothesis occurrences. Quantifier openings require compatible renaming
and substitution across both the assumptions and the conclusion. -/

namespace Logic.Reasoning

variable {S : Type} {signature : Signature S}

/-- A map from occurrences in one reusable context to occurrences in
another. It can identify occurrences, which supports both weakening and
contraction. -/
abbrev HypothesisMap {V : List S}
    (H K : List (Form signature V)) : Prop :=
  forall {formula : Form signature V}, List.Mem formula H -> List.Mem formula K

namespace HypothesisMap

variable {V W : List S}

/-- The identity occurrence map. -/
theorem identity (H : List (Form signature V)) : HypothesisMap H H :=
  fun {_} member => member

/-- Add a new occurrence at the head of both contexts. -/
theorem lift (extra : Form signature V) {H K : List (Form signature V)}
    (map : HypothesisMap H K) : HypothesisMap (extra :: H) (extra :: K) :=
  fun {_} member =>
    match member with
    | .head _ => .head _
    | .tail _ older => .tail extra (map older)

/-- Weaken the context into which a map lands. -/
theorem weakenTarget {H K L : List (Form signature V)}
    (map : HypothesisMap H K) (target : HypothesisMap K L) :
    HypothesisMap H L :=
  fun {_} member => target (map member)

end HypothesisMap

namespace Form

theorem mem_renameList_of_mem {V W : List S} (rho : Ren V W)
    {hypotheses : List (Form signature V)} {formula : Form signature V}
    (member : List.Mem formula hypotheses) :
    List.Mem (rename rho formula) (renameList rho hypotheses) := by
  induction hypotheses with
  | nil => cases member
  | cons head rest ih =>
      cases member with
      | head _ => exact List.Mem.head _
      | tail _ older => exact List.Mem.tail _ (ih older)

theorem mem_renameList_iff {V W : List S} (rho : Ren V W)
    (hypotheses : List (Form signature V)) (formula : Form signature W) :
    List.Mem formula (renameList rho hypotheses) <->
      exists source,
        List.Mem source hypotheses /\ rename rho source = formula := by
  induction hypotheses with
  | nil =>
      constructor
      case mp =>
        intro member
        cases member
      case mpr =>
        intro claim
        cases claim with
        | intro source rest =>
            cases rest with
            | intro sourceMember _ =>
                cases sourceMember
  | cons head rest ih =>
      constructor
      case mp =>
        intro member
        cases member with
        | head _ =>
            exact Exists.intro head
              (And.intro (List.Mem.head _) rfl)
        | tail _ older =>
            cases ih.mp older with
            | intro source rest =>
                cases rest with
                | intro sourceMember sourceEquality =>
                    exact Exists.intro source
                      (And.intro (List.Mem.tail _ sourceMember)
                        sourceEquality)
      case mpr =>
        intro claim
        cases claim with
        | intro source rest =>
            cases rest with
            | intro member equality =>
                rw [<- equality]
                exact mem_renameList_of_mem rho member

theorem mem_substList_of_mem {V W : List S}
    (sigma : Sub signature V W)
    {hypotheses : List (Form signature V)} {formula : Form signature V}
    (member : List.Mem formula hypotheses) :
    List.Mem (subst sigma formula) (substList sigma hypotheses) := by
  induction hypotheses with
  | nil => cases member
  | cons head rest ih =>
      cases member with
      | head _ => exact List.Mem.head _
      | tail _ older => exact List.Mem.tail _ (ih older)

theorem mem_substList_iff {V W : List S}
    (sigma : Sub signature V W)
    (hypotheses : List (Form signature V)) (formula : Form signature W) :
    List.Mem formula (substList sigma hypotheses) <->
      exists source,
        List.Mem source hypotheses /\ subst sigma source = formula := by
  induction hypotheses with
  | nil =>
      constructor
      case mp =>
        intro member
        cases member
      case mpr =>
        intro claim
        cases claim with
        | intro source rest =>
            cases rest with
            | intro sourceMember _ =>
                cases sourceMember
  | cons head rest ih =>
      constructor
      case mp =>
        intro member
        cases member with
        | head _ =>
            exact Exists.intro head
              (And.intro (List.Mem.head _) rfl)
        | tail _ older =>
            cases ih.mp older with
            | intro source rest =>
                cases rest with
                | intro sourceMember sourceEquality =>
                    exact Exists.intro source
                      (And.intro (List.Mem.tail _ sourceMember)
                        sourceEquality)
      case mpr =>
        intro claim
        cases claim with
        | intro source rest =>
            cases rest with
            | intro member equality =>
                rw [<- equality]
                exact mem_substList_of_mem sigma member

theorem subst_lift_weaken {V W : List S} {sort : S}
    (sigma : Sub signature V W) (formula : Form signature V) :
    subst (Sub.lift sort sigma) (rename (Ren.weaken sort) formula) =
      rename (Ren.weaken sort) (subst sigma formula) := by
  rw [subst_rename (Ren.weaken sort) (Sub.lift sort sigma) formula,
    rename_subst (Ren.weaken sort) sigma formula]
  apply subst_congr
  intro current x
  rfl

theorem substList_lift_weaken {V W : List S} {sort : S}
    (sigma : Sub signature V W)
    (hypotheses : List (Form signature V)) :
    substList (Sub.lift sort sigma) (renameList (Ren.weaken sort) hypotheses) =
      renameList (Ren.weaken sort) (substList sigma hypotheses) := by
  induction hypotheses with
  | nil => rfl
  | cons head rest ih =>
      simp only [renameList, substList, subst_lift_weaken, ih]

theorem renameList_lift_weaken {V W : List S} {sort : S}
    (rho : Ren V W) (hypotheses : List (Form signature V)) :
    renameList (Ren.lift sort rho)
        (renameList (Ren.weaken sort) hypotheses) =
      renameList (Ren.weaken sort) (renameList rho hypotheses) := by
  calc
    renameList (Ren.lift sort rho) (renameList (Ren.weaken sort) hypotheses) =
        renameList (Ren.comp (Ren.lift sort rho) (Ren.weaken sort))
          hypotheses := renameList_comp _ _ hypotheses
    _ = renameList (Ren.comp (Ren.weaken sort) rho) hypotheses :=
        renameList_congr _ _ (fun current x => Ren.lift_weaken sort rho current x)
          hypotheses
    _ = renameList (Ren.weaken sort) (renameList rho hypotheses) :=
        (renameList_comp _ _ hypotheses).symm

theorem rename_lift_weaken {V W : List S} {sort : S}
    (rho : Ren V W) (formula : Form signature V) :
    rename (Ren.lift sort rho) (rename (Ren.weaken sort) formula) =
      rename (Ren.weaken sort) (rename rho formula) := by
  calc
    rename (Ren.lift sort rho) (rename (Ren.weaken sort) formula) =
        rename (Ren.comp (Ren.lift sort rho) (Ren.weaken sort)) formula :=
          rename_comp _ _ formula
    _ = rename (Ren.comp (Ren.weaken sort) rho) formula :=
        rename_congr _ _ (fun current x => Ren.lift_weaken sort rho current x)
          formula
    _ = rename (Ren.weaken sort) (rename rho formula) :=
        (rename_comp _ _ formula).symm

end Form

namespace Term

theorem openBinder_rename {V W : List S} {sort result : S}
    (rho : Ren V W) (value : Term signature V sort)
    (body : Term signature (sort :: V) result) :
    rename rho (openBinder value body) =
      openBinder (rename rho value) (rename (Ren.lift sort rho) body) := by
  unfold openBinder
  rw [rename_subst]
  change Term.subst
      (fun current x => Term.rename rho (Sub.head sort value current x)) body =
    Term.subst (Sub.head sort (Term.rename rho value))
      (Term.rename (Ren.lift sort rho) body)
  rw [subst_rename]
  apply subst_congr
  intro current x
  cases x <;> rfl

end Term

namespace Form

theorem openBinder_rename {V W : List S} {sort : S}
    (rho : Ren V W) (value : Term signature V sort)
    (body : Form signature (sort :: V)) :
    rename rho (openBinder value body) =
      openBinder (Term.rename rho value) (rename (Ren.lift sort rho) body) := by
  unfold openBinder
  rw [rename_subst]
  change Form.subst
      (fun current x => Term.rename rho (Sub.head sort value current x)) body =
    Form.subst (Sub.head sort (Term.rename rho value))
      (Form.rename (Ren.lift sort rho) body)
  rw [subst_rename]
  apply subst_congr
  intro current x
  cases x <;> rfl

end Form

theorem HypothesisMap.rename {V W : List S} (rho : Ren V W)
    {H K : List (Form signature V)} (map : HypothesisMap H K) :
    HypothesisMap (Form.renameList rho H) (Form.renameList rho K) := by
  intro formula member
  cases (Form.mem_renameList_iff rho H formula).mp member with
  | intro source rest =>
      cases rest with
      | intro sourceMember sourceEquality =>
          rw [<- sourceEquality]
          exact (Form.mem_renameList_iff rho K _).mpr
            (Exists.intro source (And.intro (map sourceMember) rfl))

namespace Derives

variable {mode : RMode} {V : List S}

/-- Transport a derivation along a map of reusable hypothesis occurrences.
No rule changes its logical content during transport. -/
theorem transport {H K : List (Form signature V)}
    (map : HypothesisMap H K) {formula : Form signature V}
    (proof : Derives signature mode H formula) :
    Derives signature mode K formula := by
  revert map
  induction proof with
  | hyp member =>
      intro map
      exact .hyp (map member)
  | falseElim premise ih =>
      intro map
      exact .falseElim (ih map)
  | conjIntro left right leftIH rightIH =>
      intro map
      exact .conjIntro (leftIH map) (rightIH map)
  | conjElimLeft premise ih =>
      intro map
      exact .conjElimLeft (ih map)
  | conjElimRight premise ih =>
      intro map
      exact .conjElimRight (ih map)
  | impIntro premise ih =>
      intro map
      exact .impIntro (ih (map.lift _))
  | impElim function argument functionIH argumentIH =>
      intro map
      exact .impElim (functionIH map) (argumentIH map)
  | disjIntroLeft premise ih =>
      intro map
      exact .disjIntroLeft (ih map)
  | disjIntroRight premise ih =>
      intro map
      exact .disjIntroRight (ih map)
  | disjElim premise left right premiseIH leftIH rightIH =>
      intro map
      exact .disjElim (premiseIH map) (leftIH (map.lift _)) (rightIH (map.lift _))
  | allIntro sort body premise ih =>
      intro map
      exact .allIntro sort body (ih (HypothesisMap.rename (Ren.weaken sort) map))
  | allElim body term premise ih =>
      intro map
      exact .allElim body term (ih map)
  | exIntro body term premise ih =>
      intro map
      exact .exIntro body term (ih map)
  | exElim body target premise branch premiseIH branchIH =>
      intro map
      exact .exElim body target (premiseIH map)
        (branchIH (HypothesisMap.lift body
          (HypothesisMap.rename (Ren.weaken _) map)))
  | eqRefl term =>
      intro _
      exact .eqRefl term
  | eqReplace equality slot premise equalityIH proofIH =>
      intro map
      exact .eqReplace (equalityIH map) slot (proofIH map)
  | comp allowed producer consumer producerIH consumerIH =>
      intro map
      exact .comp allowed (producerIH map) (consumerIH (map.lift _))

/-- Add one reusable hypothesis without restricting later use. -/
theorem weaken {H : List (Form signature V)} {formula extra : Form signature V}
    (proof : Derives signature mode H formula) :
    Derives signature mode (extra :: H) formula :=
  proof.transport (fun {_} member => .tail extra member)

/-- Permute reusable hypotheses. -/
theorem exchange {H K : List (Form signature V)}
    (perm : H.Perm K) {formula : Form signature V}
    (proof : Derives signature mode H formula) :
    Derives signature mode K formula :=
  proof.transport (fun {_} member => perm.mem_iff.mp member)

/-- Remove one duplicate of a reusable hypothesis. -/
theorem contract {H : List (Form signature V)} {duplicate formula : Form signature V}
    (proof : Derives signature mode (duplicate :: duplicate :: H) formula) :
    Derives signature mode (duplicate :: H) formula :=
  proof.transport (fun {_} member => by
    cases member with
    | head _ => exact .head _
    | tail _ inner =>
        cases inner with
        | head _ => exact .head _
        | tail _ older => exact .tail duplicate older)

/-- Rename every free variable of the assumptions and conclusion of a
derivation. The map is lifted whenever a reasoning rule opens or closes a
quantifier. -/
theorem rename {V W : List S} (rho : Ren V W)
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : Derives signature mode H formula) :
    Derives signature mode (Form.renameList rho H) (Form.rename rho formula) := by
  induction proof generalizing W with
  | hyp member => exact .hyp (Form.mem_renameList_of_mem rho member)
  | falseElim premise ih => exact .falseElim (ih rho)
  | conjIntro left right leftIH rightIH =>
      exact .conjIntro (leftIH rho) (rightIH rho)
  | conjElimLeft premise ih => exact .conjElimLeft (ih rho)
  | conjElimRight premise ih => exact .conjElimRight (ih rho)
  | impIntro premise ih => exact .impIntro (ih rho)
  | impElim function argument functionIH argumentIH =>
      exact .impElim (functionIH rho) (argumentIH rho)
  | disjIntroLeft premise ih => exact .disjIntroLeft (ih rho)
  | disjIntroRight premise ih => exact .disjIntroRight (ih rho)
  | disjElim premise left right premiseIH leftIH rightIH =>
      exact .disjElim (premiseIH rho) (leftIH rho) (rightIH rho)
  | allIntro sort body premise ih =>
      have lifted := ih (Ren.lift sort rho)
      rw [Form.renameList_lift_weaken rho _] at lifted
      exact .allIntro sort (Form.rename (Ren.lift sort rho) body) lifted
  | allElim body term premise ih =>
      rw [Form.openBinder_rename rho term body]
      exact .allElim (Form.rename (Ren.lift _ rho) body)
        (Term.rename rho term) (ih rho)
  | exIntro body term premise ih =>
      have reduced := ih rho
      rw [Form.openBinder_rename rho term body] at reduced
      exact .exIntro (Form.rename (Ren.lift _ rho) body)
        (Term.rename rho term) reduced
  | exElim body target premise branch premiseIH branchIH =>
      have reducedBranch := branchIH (Ren.lift _ rho)
      simp only [Form.renameList, Form.renameList_lift_weaken rho _,
        Form.rename_lift_weaken rho target] at reducedBranch
      exact .exElim (Form.rename (Ren.lift _ rho) body)
        (Form.rename rho target) (premiseIH rho) reducedBranch
  | eqRefl term => exact .eqRefl (Term.rename rho term)
  | eqReplace equality slot premise equalityIH proofIH =>
      have reducedProof := proofIH rho
      rw [Form.openBinder_rename rho _ slot] at reducedProof
      have result := Derives.eqReplace (equalityIH rho)
        (Form.rename (Ren.lift _ rho) slot) reducedProof
      rw [<- Form.openBinder_rename rho _ slot] at result
      exact result
  | comp allowed producer consumer producerIH consumerIH =>
      exact .comp allowed (producerIH rho) (consumerIH rho)

/-- Substitute typed terms for every free variable in the assumptions and
conclusion of a derivation. The substitution is lifted under quantifiers. -/
theorem subst {V W : List S} (sigma : Sub signature V W)
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : Derives signature mode H formula) :
    Derives signature mode (Form.substList sigma H)
      (Form.subst sigma formula) := by
  induction proof generalizing W with
  | hyp member => exact .hyp (Form.mem_substList_of_mem sigma member)
  | falseElim premise ih => exact .falseElim (ih sigma)
  | conjIntro left right leftIH rightIH =>
      exact .conjIntro (leftIH sigma) (rightIH sigma)
  | conjElimLeft premise ih => exact .conjElimLeft (ih sigma)
  | conjElimRight premise ih => exact .conjElimRight (ih sigma)
  | impIntro premise ih => exact .impIntro (ih sigma)
  | impElim function argument functionIH argumentIH =>
      exact .impElim (functionIH sigma) (argumentIH sigma)
  | disjIntroLeft premise ih => exact .disjIntroLeft (ih sigma)
  | disjIntroRight premise ih => exact .disjIntroRight (ih sigma)
  | disjElim premise left right premiseIH leftIH rightIH =>
      exact .disjElim (premiseIH sigma) (leftIH sigma) (rightIH sigma)
  | allIntro sort body premise ih =>
      have lifted := ih (Sub.lift sort sigma)
      rw [Form.substList_lift_weaken sigma _] at lifted
      exact .allIntro sort (Form.subst (Sub.lift sort sigma) body) lifted
  | allElim body term premise ih =>
      rw [Form.subst_open sigma term body]
      exact .allElim (Form.subst (Sub.lift _ sigma) body)
        (Term.subst sigma term) (ih sigma)
  | exIntro body term premise ih =>
      have reduced := ih sigma
      rw [Form.subst_open sigma term body] at reduced
      exact .exIntro (Form.subst (Sub.lift _ sigma) body)
        (Term.subst sigma term) reduced
  | exElim body target premise branch premiseIH branchIH =>
      have reducedBranch := branchIH (Sub.lift _ sigma)
      simp only [Form.substList, Form.substList_lift_weaken sigma _,
        Form.subst_lift_weaken sigma target] at reducedBranch
      exact .exElim (Form.subst (Sub.lift _ sigma) body)
        (Form.subst sigma target) (premiseIH sigma) reducedBranch
  | eqRefl term => exact .eqRefl (Term.subst sigma term)
  | eqReplace equality slot premise equalityIH proofIH =>
      have reducedProof := proofIH sigma
      rw [Form.subst_open sigma _ slot] at reducedProof
      have result := Derives.eqReplace (equalityIH sigma)
        (Form.subst (Sub.lift _ sigma) slot) reducedProof
      rw [<- Form.subst_open sigma _ slot] at result
      exact result
  | comp allowed producer consumer producerIH consumerIH =>
      exact .comp allowed (producerIH sigma) (consumerIH sigma)

end Derives

end Logic.Reasoning
