import Logic.Reasoning.DataInduction
import Logic.Reasoning.Structure

/-! The reasoning judgment extended by structural induction on finite trees.
Core R proofs are embedded unchanged. A data-induction node derives a
universal formula from the displayed constructor cases of a jointly
instantiated family of motives. The case formulas universally quantify
their fields, so no fresh variable or binder can escape a premise. -/

namespace Logic.Reasoning

variable {S : Type} {signature : Signature S}

/-- R with one explicitly described generated finite-tree grammar. -/
inductive GeneratedDerives (description : DataDescription S signature) :
    RMode -> {V : List S} -> List (Form signature V) ->
      Form signature V -> Prop where
  | core {mode : RMode} {V : List S}
      {H : List (Form signature V)} {formula : Form signature V}
      (proof : Derives signature mode H formula) :
      GeneratedDerives description mode H formula
  | induct {mode : RMode} {V : List S}
      {H : List (Form signature V)}
      (motive : forall sort : S, Form signature (sort :: V))
      (cases : forall (constructor : description.Constructor),
          GeneratedDerives description mode H
            (Form.inductionCase description motive constructor))
      (target : S) :
      GeneratedDerives description mode H (.all target (motive target))

namespace GeneratedDerives

variable {description : DataDescription S signature}

/-- Import every ordinary derivation. -/
theorem ofDerives {mode : RMode} {V : List S}
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : Derives signature mode H formula) :
    GeneratedDerives description mode H formula :=
  .core proof

/-- The induction constructor exposes an obligation for every selected
constructor. There is no accepted induction form with a missing case. -/
theorem induct_case_obligation {mode : RMode} {V : List S}
    {H : List (Form signature V)}
    (motive : forall sort : S, Form signature (sort :: V))
    (cases : forall (constructor : description.Constructor),
      GeneratedDerives description mode H
        (Form.inductionCase description motive constructor))
    (constructor : description.Constructor) :
    GeneratedDerives description mode H
      (Form.inductionCase description motive constructor) :=
  cases constructor

/-- Transport reusable hypothesis occurrences through every generated
induction subtree. The constructor cases retain their displayed formulas. -/
theorem transport {mode : RMode} {V : List S}
    {H K : List (Form signature V)}
    (map : HypothesisMap H K) {formula : Form signature V}
    (proof : GeneratedDerives description mode H formula) :
    GeneratedDerives description mode K formula := by
  induction proof with
  | core ordinary => exact .core (ordinary.transport map)
  | induct motive cases target casesIH =>
      exact .induct motive (fun constructor => casesIH constructor)
        target

theorem weaken {mode : RMode} {V : List S}
    {H : List (Form signature V)} {formula extra : Form signature V}
    (proof : GeneratedDerives description mode H formula) :
    GeneratedDerives description mode (extra :: H) formula :=
  proof.transport (fun {_} member => .tail extra member)

theorem exchange {mode : RMode} {V : List S}
    {H K : List (Form signature V)} (perm : H.Perm K)
    {formula : Form signature V}
    (proof : GeneratedDerives description mode H formula) :
    GeneratedDerives description mode K formula :=
  proof.transport (fun {_} member => perm.mem_iff.mp member)

theorem contract {mode : RMode} {V : List S}
    {H : List (Form signature V)} {duplicate formula : Form signature V}
    (proof : GeneratedDerives description mode (duplicate :: duplicate :: H)
      formula) :
    GeneratedDerives description mode (duplicate :: H) formula :=
  proof.transport (fun {_} member => by
    cases member with
    | head _ => exact .head _
    | tail _ inner =>
        cases inner with
        | head _ => exact .head _
        | tail _ older => exact .tail duplicate older)

/-- Rename every free variable in a generated derivation. Every constructor
case is renamed with the same motive action, while displayed data fields
remain quantified. -/
theorem rename {mode : RMode} {V W : List S} (rho : Ren V W)
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : GeneratedDerives description mode H formula) :
    GeneratedDerives description mode (Form.renameList rho H)
      (Form.rename rho formula) := by
  induction proof generalizing W with
  | core ordinary =>
      exact .core (ordinary.rename rho)
  | induct motive cases target casesIH =>
      exact .induct
        (fun sort => Form.rename (Ren.lift sort rho) (motive sort))
        (fun constructor => by
          have reduced := casesIH constructor rho
          rw [Form.inductionCase_rename] at reduced
          exact reduced)
        target

/-- Substitute typed terms for every free variable in a generated
derivation. Every constructor case is substituted with the same lifted
motive action, while displayed data fields remain quantified. -/
theorem subst {mode : RMode} {V W : List S}
    (sigma : Sub signature V W)
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : GeneratedDerives description mode H formula) :
    GeneratedDerives description mode (Form.substList sigma H)
      (Form.subst sigma formula) := by
  induction proof generalizing W with
  | core ordinary =>
      exact .core (ordinary.subst sigma)
  | induct motive cases target casesIH =>
      exact .induct
        (fun sort => Form.subst (Sub.lift sort sigma) (motive sort))
        (fun constructor => by
          have reduced := casesIH constructor sigma
          rw [Form.inductionCase_subst] at reduced
          exact reduced)
        target

end GeneratedDerives

end Logic.Reasoning
