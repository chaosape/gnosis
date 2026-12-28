import Logic.Reasoning.Declarations.RecursionTheory
import Logic.Reasoning.GeneratedCutElimination

/-! Structural laws for the recursive extension of R. The equation rule is
closed and contains no cut, so transport, renaming, substitution and cut
elimination preserve it without a new proof assumption. -/

namespace Logic.Reasoning

variable {S : Type} {signature : Signature S}

namespace Term

theorem rename_eq_subst_of_var {V W : List S}
    (rho : Ren V W) (sigma : Sub signature V W)
    (agree : forall sort entry, sigma sort entry = .var (rho sort entry)) :
    forall {sort : S} (term : Term signature V sort),
      Term.rename rho term = Term.subst sigma term := by
  intro sort term
  induction term with
  | var entry =>
      simp only [Term.rename, Term.subst]
      exact (agree _ entry).symm
  | apply symbol arguments induction =>
      simp only [Term.rename, Term.subst]
      congr 1
      funext index
      exact induction index

end Term

namespace Form

theorem rename_eq_subst_of_var {V W : List S}
    (rho : Ren V W) (sigma : Sub signature V W)
    (agree : forall sort entry, sigma sort entry = .var (rho sort entry)) :
    forall formula : Form signature V,
      Form.rename rho formula = Form.subst sigma formula := by
  intro formula
  induction formula generalizing W with
  | atom relation arguments =>
      simp only [Form.rename, Form.subst]
      congr 1
      funext index
      exact Term.rename_eq_subst_of_var rho sigma agree (arguments index)
  | eq left right =>
      simp only [Form.rename, Form.subst]
      rw [Term.rename_eq_subst_of_var rho sigma agree left,
        Term.rename_eq_subst_of_var rho sigma agree right]
  | false => rfl
  | conj left right leftInduction rightInduction =>
      simp only [Form.rename, Form.subst]
      rw [leftInduction rho sigma agree, rightInduction rho sigma agree]
  | disj left right leftInduction rightInduction =>
      simp only [Form.rename, Form.subst]
      rw [leftInduction rho sigma agree, rightInduction rho sigma agree]
  | imp antecedent consequent antecedentInduction consequentInduction =>
      simp only [Form.rename, Form.subst]
      rw [antecedentInduction rho sigma agree,
        consequentInduction rho sigma agree]
  | all sort body induction =>
      simp only [Form.rename, Form.subst]
      apply congrArg (Form.all sort)
      apply induction (Ren.lift sort rho) (Sub.lift sort sigma)
      intro current entry
      cases entry with
      | head => rfl
      | tail extra older =>
          simp only [Sub.lift]
          rw [agree]
          rfl
  | ex sort body induction =>
      simp only [Form.rename, Form.subst]
      apply congrArg (Form.ex sort)
      apply induction (Ren.lift sort rho) (Sub.lift sort sigma)
      intro current entry
      cases entry with
      | head => rfl
      | tail extra older =>
          simp only [Sub.lift]
          rw [agree]
          rfl

theorem rename_empty_eq_subst_empty (target : List S)
    (formula : Form signature []) :
    @Form.rename S signature [] target
        (fun sort entry => False.elim (Var.empty sort entry)) formula =
      @Form.subst S [] target signature
        (fun sort entry => False.elim (Var.empty sort entry)) formula :=
  rename_eq_subst_of_var
    (fun sort entry => False.elim (Var.empty sort entry))
    (fun sort entry => False.elim (Var.empty sort entry))
    (fun sort entry => False.elim (Var.empty sort entry)) formula

end Form

namespace FunctionDefinition

variable {description : DataDescription S signature}
variable (definition : FunctionDefinition description)

theorem equationFormulaAt_rename {V W : List S} (rho : Ren V W)
    (constructor : description.ConstructorAt definition.recursiveSort) :
    Form.rename rho (definition.equationFormulaAt V constructor) =
      definition.equationFormulaAt W constructor := by
  unfold equationFormulaAt
  rw [Form.rename_comp]
  apply Form.rename_congr
  intro sort entry
  exact False.elim (Var.empty sort entry)

theorem equationFormulaAt_subst {V W : List S}
    (sigma : Sub signature V W)
    (constructor : description.ConstructorAt definition.recursiveSort) :
    Form.subst sigma (definition.equationFormulaAt V constructor) =
      definition.equationFormulaAt W constructor := by
  unfold equationFormulaAt
  rw [Form.subst_rename]
  have compared :
      Form.subst (fun current entry =>
        sigma current (False.elim (Var.empty current entry)))
          (definition.equationFormula constructor) =
        Form.subst (fun sort entry => False.elim (Var.empty sort entry))
          (definition.equationFormula constructor) := by
    apply Form.subst_congr
    intro sort entry
    exact False.elim (Var.empty sort entry)
  rw [compared]
  exact (Form.rename_empty_eq_subst_empty W
    (definition.equationFormula constructor)).symm

end FunctionDefinition

theorem HypothesisMap.subst {V W : List S}
    (sigma : Sub signature V W)
    {H K : List (Form signature V)} (map : HypothesisMap H K) :
    HypothesisMap (Form.substList sigma H) (Form.substList sigma K) := by
  intro formula member
  cases (Form.mem_substList_iff sigma H formula).mp member with
  | intro source rest =>
      cases rest with
      | intro sourceMember sourceEquality =>
          rw [<- sourceEquality]
          exact (Form.mem_substList_iff sigma K _).mpr
            (Exists.intro source (And.intro (map sourceMember) rfl))

namespace RecursiveDerives

variable {rank : signature.Function -> Nat}
variable {description : DataDescription S signature}
variable {definition : FunctionDefinition description}
variable {checked : CheckedDefinition rank definition}

theorem embedGenerated {mode : RMode} {V : List S}
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : GeneratedDerives description mode H formula) :
    RecursiveDerives rank definition checked mode H formula :=
  .core proof

theorem transport {mode : RMode} {V : List S}
    {H K : List (Form signature V)} (map : HypothesisMap H K)
    {formula : Form signature V}
    (proof : RecursiveDerives rank definition checked mode H formula) :
    RecursiveDerives rank definition checked mode K formula := by
  revert map
  induction proof with
  | core generated =>
      intro map
      exact .core (generated.transport map)
  | equation constructor =>
      intro map
      exact .equation constructor
  | equationInstance constructor fieldTerms parameterTerms =>
      intro map
      exact .equationInstance constructor fieldTerms parameterTerms
  | allIntro sort body premise ih =>
      intro map
      exact .allIntro sort body
        (ih (HypothesisMap.rename (Ren.weaken sort) map))
  | impIntro premise ih =>
      intro map
      exact .impIntro (ih (map.lift _))
  | impElim function argument functionIH argumentIH =>
      intro map
      exact .impElim (functionIH map) (argumentIH map)
  | allElim body term premise ih =>
      intro map
      exact .allElim body term (ih map)
  | eqReplace equality slot premise equalityIH proofIH =>
      intro map
      exact .eqReplace (equalityIH map) slot (proofIH map)
  | induct motive cases target casesIH =>
      intro map
      exact .induct motive (fun constructor => casesIH constructor map) target

theorem rename {mode : RMode} {V W : List S} (rho : Ren V W)
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : RecursiveDerives rank definition checked mode H formula) :
    RecursiveDerives rank definition checked mode (Form.renameList rho H)
      (Form.rename rho formula) := by
  induction proof generalizing W with
  | core generated => exact .core (generated.rename rho)
  | equation constructor =>
      rw [definition.equationFormulaAt_rename rho constructor]
      exact .equation constructor
  | equationInstance constructor fieldTerms parameterTerms =>
      rw [definition.equationInstance_rename rho constructor
        fieldTerms parameterTerms]
      exact .equationInstance constructor
        (fun index => Term.rename rho (fieldTerms index))
        (fun parameter => Term.rename rho (parameterTerms parameter))
  | allIntro sort body premise ih =>
      have lifted := ih (Ren.lift sort rho)
      rw [Form.renameList_lift_weaken rho _] at lifted
      exact .allIntro sort (Form.rename (Ren.lift sort rho) body) lifted
  | impIntro premise ih =>
      have reduced := ih rho
      simp only [Form.renameList] at reduced
      exact .impIntro reduced
  | impElim function argument functionIH argumentIH =>
      exact .impElim (functionIH rho) (argumentIH rho)
  | allElim body term premise ih =>
      have reduced := ih rho
      rw [Form.openBinder_rename rho term body]
      exact .allElim (Form.rename (Ren.lift _ rho) body)
        (Term.rename rho term) reduced
  | eqReplace equality slot premise equalityIH proofIH =>
      have reducedProof := proofIH rho
      rw [Form.openBinder_rename rho _ slot] at reducedProof
      have result := RecursiveDerives.eqReplace (equalityIH rho)
        (Form.rename (Ren.lift _ rho) slot) reducedProof
      rw [<- Form.openBinder_rename rho _ slot] at result
      exact result
  | induct motive cases target casesIH =>
      exact .induct
        (fun sort => Form.rename (Ren.lift sort rho) (motive sort))
        (fun constructor => by
          have reduced := casesIH constructor rho
          rw [Form.inductionCase_rename] at reduced
          exact reduced)
        target

theorem subst {mode : RMode} {V W : List S}
    (sigma : Sub signature V W)
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : RecursiveDerives rank definition checked mode H formula) :
    RecursiveDerives rank definition checked mode (Form.substList sigma H)
      (Form.subst sigma formula) := by
  induction proof generalizing W with
  | core generated => exact .core (generated.subst sigma)
  | equation constructor =>
      rw [definition.equationFormulaAt_subst sigma constructor]
      exact .equation constructor
  | equationInstance constructor fieldTerms parameterTerms =>
      rw [definition.equationInstance_subst sigma constructor
        fieldTerms parameterTerms]
      exact .equationInstance constructor
        (fun index => Term.subst sigma (fieldTerms index))
        (fun parameter => Term.subst sigma (parameterTerms parameter))
  | allIntro sort body premise ih =>
      have lifted := ih (Sub.lift sort sigma)
      rw [Form.substList_lift_weaken sigma _] at lifted
      exact .allIntro sort (Form.subst (Sub.lift sort sigma) body) lifted
  | impIntro premise ih =>
      have reduced := ih sigma
      simp only [Form.substList] at reduced
      exact .impIntro reduced
  | impElim function argument functionIH argumentIH =>
      exact .impElim (functionIH sigma) (argumentIH sigma)
  | allElim body term premise ih =>
      have reduced := ih sigma
      rw [Form.subst_open sigma term body]
      exact .allElim (Form.subst (Sub.lift _ sigma) body)
        (Term.subst sigma term) reduced
  | eqReplace equality slot premise equalityIH proofIH =>
      have reducedProof := proofIH sigma
      rw [Form.subst_open sigma _ slot] at reducedProof
      have result := RecursiveDerives.eqReplace (equalityIH sigma)
        (Form.subst (Sub.lift _ sigma) slot) reducedProof
      rw [<- Form.subst_open sigma _ slot] at result
      exact result
  | induct motive cases target casesIH =>
      exact .induct
        (fun sort => Form.subst (Sub.lift sort sigma) (motive sort))
        (fun constructor => by
          have reduced := casesIH constructor sigma
          rw [Form.inductionCase_subst] at reduced
          exact reduced)
        target

theorem eliminateCuts {V : List S}
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : RecursiveDerives rank definition checked .full H formula) :
    RecursiveDerives rank definition checked .free H formula := by
  induction proof with
  | core generated => exact .core (GeneratedDerives.eliminateCuts generated)
  | equation constructor => exact .equation constructor
  | equationInstance constructor fieldTerms parameterTerms =>
      exact .equationInstance constructor fieldTerms parameterTerms
  | allIntro sort body premise ih => exact .allIntro sort body ih
  | impIntro premise ih => exact .impIntro ih
  | impElim function argument functionIH argumentIH =>
      exact .impElim functionIH argumentIH
  | allElim body term premise ih => exact .allElim body term ih
  | eqReplace equality slot premise equalityIH proofIH =>
      exact .eqReplace equalityIH slot proofIH
  | induct motive cases target casesIH =>
      exact .induct motive (fun constructor => casesIH constructor) target

theorem embedFree {V : List S}
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : RecursiveDerives rank definition checked .free H formula) :
    RecursiveDerives rank definition checked .full H formula := by
  induction proof with
  | core generated => exact .core (GeneratedDerives.embedFree generated)
  | equation constructor => exact .equation constructor
  | equationInstance constructor fieldTerms parameterTerms =>
      exact .equationInstance constructor fieldTerms parameterTerms
  | allIntro sort body premise ih => exact .allIntro sort body ih
  | impIntro premise ih => exact .impIntro ih
  | impElim function argument functionIH argumentIH =>
      exact .impElim functionIH argumentIH
  | allElim body term premise ih => exact .allElim body term ih
  | eqReplace equality slot premise equalityIH proofIH =>
      exact .eqReplace equalityIH slot proofIH
  | induct motive cases target casesIH =>
      exact .induct motive (fun constructor => casesIH constructor) target

/-- Reflexivity remains available when any checked recursive equation may
be used in a derivation. -/
theorem eqRefl {mode : RMode} {V : List S}
    {H : List (Form signature V)} {sort : S}
    (term : Term signature V sort) :
    RecursiveDerives rank definition checked mode H (.eq term term) :=
  .core (.core (.eqRefl term))

/-- A reusable R hypothesis remains available in the recursive extension. -/
theorem hyp {mode : RMode} {V : List S}
    {H : List (Form signature V)} {formula : Form signature V}
    (member : List.Mem formula H) :
    RecursiveDerives rank definition checked mode H formula :=
  .core (.core (.hyp member))

/-- Symmetry of equality through the checked one-slot replacement rule. -/
theorem eqSymm {mode : RMode} {V : List S}
    {H : List (Form signature V)} {sort : S}
    {left right : Term signature V sort}
    (equality : RecursiveDerives rank definition checked mode H
      (.eq left right)) :
    RecursiveDerives rank definition checked mode H (.eq right left) := by
  let slot : Form signature (sort :: V) :=
    .eq (.var (Var.head (V := V) sort))
      (Term.rename (Ren.weaken sort) left)
  rw [<- Derives.openBinder_eq_head right left]
  refine .eqReplace equality slot ?_
  rw [Derives.openBinder_eq_head left left]
  exact eqRefl left

/-- Transitivity of equality through the checked one-slot replacement rule. -/
theorem eqTrans {mode : RMode} {V : List S}
    {H : List (Form signature V)} {sort : S}
    {left middle right : Term signature V sort}
    (first : RecursiveDerives rank definition checked mode H
      (.eq left middle))
    (second : RecursiveDerives rank definition checked mode H
      (.eq middle right)) :
    RecursiveDerives rank definition checked mode H (.eq left right) := by
  let slot : Form signature (sort :: V) :=
    .eq (Term.rename (Ren.weaken sort) left)
      (.var (Var.head (V := V) sort))
  rw [<- Derives.openBinder_eq_tail left right]
  refine .eqReplace second slot ?_
  rw [Derives.openBinder_eq_tail left middle]
  exact first

/-- Equality replacement beneath any one-hole reasoning term context. -/
theorem eqCongr {mode : RMode} {V : List S}
    {H : List (Form signature V)} {sort result : S}
    (context : Term signature (sort :: V) result)
    {left right : Term signature V sort}
    (equality : RecursiveDerives rank definition checked mode H
      (.eq left right)) :
    RecursiveDerives rank definition checked mode H
      (.eq (Term.openBinder left context)
        (Term.openBinder right context)) := by
  let slot : Form signature (sort :: V) :=
    .eq context
      (Term.rename (Ren.weaken sort) (Term.openBinder right context))
  have symmetric : RecursiveDerives rank definition checked mode H
      (.eq right left) := eqSymm equality
  have opened : RecursiveDerives rank definition checked mode H
      (Form.openBinder left slot) := by
    refine .eqReplace symmetric slot ?_
    change RecursiveDerives rank definition checked mode H
      (.eq (Term.openBinder right context)
        (Term.openBinder right
          (Term.rename (Ren.weaken sort) (Term.openBinder right context))))
    rw [Term.open_weaken]
    exact eqRefl _
  change RecursiveDerives rank definition checked mode H
    (.eq (Term.openBinder left context)
      (Term.openBinder left
        (Term.rename (Ren.weaken sort) (Term.openBinder right context)))) at opened
  rw [Term.open_weaken] at opened
  exact opened

end RecursiveDerives

end Logic.Reasoning
