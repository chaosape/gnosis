import Logic.Reasoning.Declarations.RecursionDerivation
import Logic.Reasoning.Declarations.RecursionSoundness

/-! R extended by a finite family of checked recursive definitions.

The single-definition judgment `RecursiveDerives` cannot combine equations
from two different definitions in one derivation.  A `DefinitionFamily`
records the shared grammar, the common helper rank, the checked definitions,
and the syntactic conditions that exclude a constructor clash and duplicate
heads.  `JointDerives` is the corresponding reasoning judgment. -/

namespace Logic.Reasoning

variable {S : Type} {signature : Signature S}

/-- A finite family of checked recursive definitions over one data
description and one decreasing helper rank. -/
structure DefinitionFamily (description : DataDescription S signature)
    (rank : signature.Function -> Nat) where
  size : Nat
  definition : Fin size -> FunctionDefinition description
  checked : forall index, CheckedDefinition rank (definition index)
  disjoint : forall index, (definition index).DisjointHead
  distinct : forall {left right : Fin size},
    (definition left).function = (definition right).function -> left = right

variable {description : DataDescription S signature}
variable {rank : signature.Function -> Nat}

namespace DefinitionFamily

/-- The index carrier is the finite ordinal determined by the recorded size. -/
abbrev Index (family : DefinitionFamily description rank) := Fin family.size

/-- Equality of defined function symbols is exactly equality of family indices. -/
theorem function_eq_iff {family : DefinitionFamily description rank}
    {left right : family.Index} :
    (family.definition left).function = (family.definition right).function <->
      left = right := by
  constructor
  case mp => exact family.distinct
  case mpr =>
    intro equal
    rw [equal]

/-- Every defined symbol is disjoint from every generated-data constructor. -/
theorem function_ne_constructor {family : DefinitionFamily description rank}
    (index : family.Index) (constructor : description.Constructor) :
    ((family.definition index).function = description.function constructor) -> False :=
  family.disjoint index constructor

end DefinitionFamily

/-- One model interpretation admits every checked definition in a family and
uses a single generated-data realization for all of them. The equality
fields prevent unrelated realizations from being combined by accident. -/
structure JointRealization (family : DefinitionFamily description rank)
    (model : KripkeModel S signature) where
  data : DataRealization description model
  equation : forall index : family.Index,
    (family.definition index).EquationRealization model
  common : forall index : family.Index,
    (equation index).data = data

/-- R extended by the equations of every definition in a finite family,
generated-data induction, and the ordinary logical rules. -/
inductive JointDerives (family : DefinitionFamily description rank) :
    RMode -> {V : List S} -> List (Form signature V) ->
      Form signature V -> Prop where
  | hyp {mode : RMode} {V : List S}
      {H : List (Form signature V)} {formula : Form signature V}
      (member : List.Mem formula H) :
      JointDerives family mode H formula
  | falseElim {mode : RMode} {V : List S}
      {H : List (Form signature V)} {formula : Form signature V}
      (proof : JointDerives family mode H .false) :
      JointDerives family mode H formula
  | conjIntro {mode : RMode} {V : List S}
      {H : List (Form signature V)} {left right : Form signature V}
      (leftProof : JointDerives family mode H left)
      (rightProof : JointDerives family mode H right) :
      JointDerives family mode H (.conj left right)
  | conjElimLeft {mode : RMode} {V : List S}
      {H : List (Form signature V)} {left right : Form signature V}
      (proof : JointDerives family mode H (.conj left right)) :
      JointDerives family mode H left
  | conjElimRight {mode : RMode} {V : List S}
      {H : List (Form signature V)} {left right : Form signature V}
      (proof : JointDerives family mode H (.conj left right)) :
      JointDerives family mode H right
  | impIntro {mode : RMode} {V : List S}
      {H : List (Form signature V)} {antecedent consequent : Form signature V}
      (proof : JointDerives family mode (antecedent :: H) consequent) :
      JointDerives family mode H (.imp antecedent consequent)
  | impElim {mode : RMode} {V : List S}
      {H : List (Form signature V)} {antecedent consequent : Form signature V}
      (function : JointDerives family mode H (.imp antecedent consequent))
      (argument : JointDerives family mode H antecedent) :
      JointDerives family mode H consequent
  | disjIntroLeft {mode : RMode} {V : List S}
      {H : List (Form signature V)} {left right : Form signature V}
      (proof : JointDerives family mode H left) :
      JointDerives family mode H (.disj left right)
  | disjIntroRight {mode : RMode} {V : List S}
      {H : List (Form signature V)} {left right : Form signature V}
      (proof : JointDerives family mode H right) :
      JointDerives family mode H (.disj left right)
  | disjElim {mode : RMode} {V : List S}
      {H : List (Form signature V)}
      {left right goal : Form signature V}
      (proof : JointDerives family mode H (.disj left right))
      (leftProof : JointDerives family mode (left :: H) goal)
      (rightProof : JointDerives family mode (right :: H) goal) :
      JointDerives family mode H goal
  | allIntro {mode : RMode} {V : List S}
      {H : List (Form signature V)} (sort : S)
      (body : Form signature (sort :: V))
      (proof : JointDerives family mode
        (Form.renameList (Ren.weaken sort) H) body) :
      JointDerives family mode H (.all sort body)
  | allElim {mode : RMode} {V : List S}
      {H : List (Form signature V)} {sort : S}
      (body : Form signature (sort :: V)) (term : Term signature V sort)
      (proof : JointDerives family mode H (.all sort body)) :
      JointDerives family mode H (Form.openBinder term body)
  | exIntro {mode : RMode} {V : List S}
      {H : List (Form signature V)} {sort : S}
      (body : Form signature (sort :: V)) (term : Term signature V sort)
      (proof : JointDerives family mode H (Form.openBinder term body)) :
      JointDerives family mode H (.ex sort body)
  | exElim {mode : RMode} {V : List S}
      {H : List (Form signature V)} {sort : S}
      (body : Form signature (sort :: V)) (goal : Form signature V)
      (proof : JointDerives family mode H (.ex sort body))
      (branch : JointDerives family mode
        (body :: Form.renameList (Ren.weaken sort) H)
        (Form.rename (Ren.weaken sort) goal)) :
      JointDerives family mode H goal
  | eqRefl {mode : RMode} {V : List S}
      {H : List (Form signature V)} {sort : S}
      (term : Term signature V sort) :
      JointDerives family mode H (.eq term term)
  | eqReplace {mode : RMode} {V : List S}
      {H : List (Form signature V)} {sort : S}
      {left right : Term signature V sort}
      (equality : JointDerives family mode H (.eq left right))
      (slot : Form signature (sort :: V))
      (proof : JointDerives family mode H (Form.openBinder left slot)) :
      JointDerives family mode H (Form.openBinder right slot)
  | comp {mode : RMode} {V : List S}
      {H : List (Form signature V)} {middle goal : Form signature V}
      (allowed : FullOnly mode)
      (producer : JointDerives family mode H middle)
      (consumer : JointDerives family mode (middle :: H) goal) :
      JointDerives family mode H goal
  | equation {mode : RMode} {V : List S}
      {H : List (Form signature V)} (index : family.Index)
      (constructor : description.ConstructorAt
        (family.definition index).recursiveSort) :
      JointDerives family mode H
        ((family.definition index).equationFormulaAt V constructor)
  | equationInstance {mode : RMode} {V : List S}
      {H : List (Form signature V)} (index : family.Index)
      (constructor : description.ConstructorAt
        (family.definition index).recursiveSort)
      (fieldTerms : (field : Fin
        (description.grammar.fields constructor).length) ->
          Term signature V (description.grammar.fields constructor)[field])
      (parameterTerms : (parameter : Fin
        (family.definition index).plan.parameterSorts.length) ->
          Term signature V
            (family.definition index).plan.parameterSorts[parameter]) :
      JointDerives family mode H
        ((family.definition index).equationInstance constructor
          fieldTerms parameterTerms)
  | induct {mode : RMode} {V : List S}
      {H : List (Form signature V)}
      (motive : forall sort : S, Form signature (sort :: V))
      (cases : forall (constructor : description.Constructor),
          JointDerives family mode H
            (Form.inductionCase description motive constructor))
      (target : S) :
      JointDerives family mode H (.all target (motive target))
  | constructorClash {mode : RMode} {V : List S}
      {H : List (Form signature V)}
      (left right : description.Constructor)
      (different : left = right -> False)
      (sameResult : description.resultSort right = description.resultSort left)
      (leftArguments : (index : Fin (signature.functionArguments
        (description.function left)).length) ->
          Term signature V
            ((signature.functionArguments
              (description.function left))[index]))
      (rightArguments : (index : Fin (signature.functionArguments
        (description.function right)).length) ->
          Term signature V
            ((signature.functionArguments
              (description.function right))[index]))
      (equality : JointDerives family mode H
        (.eq
          (Term.apply (signature := signature)
            (description.function left) leftArguments)
          (cast (congrArg (fun current => Term signature V current) sameResult)
            (Term.apply (signature := signature)
              (description.function right) rightArguments)))) :
      JointDerives family mode H (.false (V := V))
  | constructorInject {mode : RMode} {V : List S}
      {H : List (Form signature V)} {sort : S}
      (constructor : description.ConstructorAt sort)
      (index : Fin (signature.functionArguments
        (description.function constructor.1)).length)
      (leftArguments : (position : Fin (signature.functionArguments
        (description.function constructor.1)).length) ->
          Term signature V
            ((signature.functionArguments
              (description.function constructor.1))[position]))
      (rightArguments : (position : Fin (signature.functionArguments
        (description.function constructor.1)).length) ->
          Term signature V
            ((signature.functionArguments
              (description.function constructor.1))[position]))
      (equality : JointDerives family mode H
        (.eq
          (Term.apply (signature := signature)
            (description.function constructor.1) leftArguments)
          (Term.apply (signature := signature)
            (description.function constructor.1) rightArguments))) :
      JointDerives family mode H
        (.eq (leftArguments index) (rightArguments index))

/-! Generated-tree induction is sound when every case is justified in the
joint judgment and all definitions share one data realization. -/
namespace JointInduction

variable {family : DefinitionFamily description rank}

theorem sound {V : List S} {H : List (Form signature V)}
    (motive : forall sort : S, Form signature (sort :: V))
    (casesForces : forall (constructor : description.Constructor),
      forall (model : KripkeModel S signature),
        JointRealization family model ->
        forall (world : model.frame.World) (environment : Env model V),
          Satisfies model world environment H ->
          Form.Forces model world environment
            (Form.inductionCase description motive constructor))
    (target : S) :
    forall (model : KripkeModel S signature),
      JointRealization family model ->
      forall (world : model.frame.World) (environment : Env model V),
        Satisfies model world environment H ->
        Form.Forces model world environment
          (.all target (motive target)) := by
  intro model joint world environment satisfied
  let realized := joint.data
  unfold Form.Forces
  intro future order value
  let property : forall sort : S,
      Data.Tree description.grammar sort -> Prop :=
    fun sort tree =>
      forall (environment : Env model V),
        Satisfies model world environment H ->
          Form.Forces model world
            (Env.extend environment
              ((realized.carrierEquiv sort).invFun tree))
            (motive sort)
  have allTrees : forall {sort : S}
      (tree : Data.Tree description.grammar sort), property sort tree := by
    apply Data.Tree.induction (grammar := description.grammar) property
    intro sort constructor children ih environment satisfiedHere
    have nodeSound : Form.Forces model world
        (Env.extend environment
          ((realized.carrierEquiv sort).invFun
            (Data.Tree.node constructor children)))
        (motive sort) := by
      cases constructor with
      | mk entry equality =>
          cases equality
          change Form.Forces model world
            (Env.extend environment
              ((realized.carrierEquiv
                (description.resultSort entry)).invFun
                (Data.Tree.node
                  ({ val := entry, property := rfl } :
                    description.grammar.Constructor
                      (description.resultSort entry)) children)))
            (motive (description.resultSort entry))
          let function := description.function entry
          let fields := signature.functionArguments function
          let arguments : (index : Fin fields.length) ->
              model.Carrier (getElem fields index index.isLt) :=
            fun index =>
              (realized.carrierEquiv
                (getElem fields index index.isLt)).invFun (children index)
          let fieldEnvironment := Env.extendPrefix fields arguments environment
          let hypotheses : List (Form signature (fields ++ V)) :=
            (List.finRange fields.length).map
              (fun index => Form.constructorHypothesis description motive
                entry index)
          let targetFormula : Form signature (fields ++ V) :=
            Form.instantiateUnder fields
              (Form.constructorTerm description entry)
              (motive (description.resultSort entry))
          have caseHolds := casesForces entry model joint world
            environment satisfiedHere
          rw [Form.inductionCase_eq] at caseHolds
          change Form.Forces model world environment
            (Form.quantifyFields fields
              (hypotheses.foldr Form.imp targetFormula)) at caseHolds
          have bodyHolds := Form.forces_quantifyFields_apply fields
            (hypotheses.foldr Form.imp targetFormula)
            world environment caseHolds world (model.frame.refl world)
            arguments
          have targetHolds := (Form.forces_foldr_imp hypotheses targetFormula
            world fieldEnvironment).mp bodyHolds world (model.frame.refl world)
            (by
              intro hypothesis member
              cases List.mem_map.mp member with
              | intro index rest =>
                  cases rest with
                  | intro _ equality =>
                      rw [<- equality]
                      change Form.Forces model world fieldEnvironment
                        (Form.instantiateUnder fields
                          (.var (Var.inPrefix (V := V) fields index))
                          (motive (getElem fields index index.isLt)))
                      rw [Form.forces_instantiateUnder fields
                        (.var (Var.inPrefix (V := V) fields index))
                        (motive (getElem fields index index.isLt))
                        world fieldEnvironment]
                      rw [Env.extendPrefix_underPrefix fields arguments
                        environment]
                      have evalVar : Term.eval fieldEnvironment
                          (.var (Var.inPrefix (V := V) fields index)) =
                            arguments index :=
                        Env.extendPrefix_inPrefix fields arguments
                          environment index
                      rw [evalVar]
                      change Form.Forces model world
                        (Env.extend environment
                          ((realized.carrierEquiv
                            (getElem fields index index.isLt)).invFun
                            (children index)))
                        (motive (getElem fields index index.isLt))
                      exact ih index environment satisfiedHere)
          rw [Form.forces_instantiateUnder fields
            (Form.constructorTerm description entry)
            (motive (description.resultSort entry)) world fieldEnvironment]
            at targetHolds
          rw [Env.extendPrefix_underPrefix fields arguments environment]
            at targetHolds
          rw [Term.eval_constructorTerm description entry fieldEnvironment
            arguments (by
              intro index
              exact Env.extendPrefix_inPrefix fields arguments
                environment index)] at targetHolds
          have agreement := realized.constructor_agrees entry arguments
          dsimp [DataDescription.grammar] at agreement
          have childMap :
              (fun index : Fin (signature.functionArguments
                  (description.function entry)).length =>
                (realized.carrierEquiv
                  (getElem (signature.functionArguments
                    (description.function entry)) index index.isLt)).toFun
                    (arguments index)) = children := by
            funext index
            exact (realized.carrierEquiv
              (getElem (signature.functionArguments
                (description.function entry)) index index.isLt)).right_inv
                (children index)
          change (realized.carrierEquiv (description.resultSort entry)).toFun
              (model.functionInterpretation (description.function entry) arguments) =
            Data.Tree.node
              ({ val := entry, property := rfl } :
                description.grammar.Constructor
                  (description.resultSort entry))
              (fun index => (realized.carrierEquiv
                (getElem (signature.functionArguments
                  (description.function entry)) index index.isLt)).toFun
                  (arguments index)) at agreement
          rw [childMap] at agreement
          have inverse :
              (realized.carrierEquiv (description.resultSort entry)).invFun
                  (Data.Tree.node
                    ({ val := entry, property := rfl } :
                      description.grammar.Constructor
                        (description.resultSort entry)) children) =
                model.functionInterpretation (description.function entry)
                  arguments := by
            rw [<- agreement]
            exact (realized.carrierEquiv
              (description.resultSort entry)).left_inv _
          rw [inverse]
          exact targetHolds
    exact nodeSound
  have current := allTrees ((realized.carrierEquiv target).toFun value)
    environment satisfied
  rw [(realized.carrierEquiv target).left_inv value] at current
  exact Form.forces_mono (motive target) world future
    (Env.extend environment value) order current

end JointInduction

namespace JointDerives

variable {family : DefinitionFamily description rank}

/-- Embed an ordinary R derivation. -/
theorem ofDerives {mode : RMode} {V : List S}
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : Derives signature mode H formula) :
    JointDerives family mode H formula := by
  induction proof with
  | hyp member => exact .hyp member
  | falseElim premise ih => exact .falseElim ih
  | conjIntro left right leftIH rightIH =>
      exact .conjIntro leftIH rightIH
  | conjElimLeft premise ih => exact .conjElimLeft ih
  | conjElimRight premise ih => exact .conjElimRight ih
  | impIntro premise ih => exact .impIntro ih
  | impElim function argument functionIH argumentIH =>
      exact .impElim functionIH argumentIH
  | disjIntroLeft premise ih => exact .disjIntroLeft ih
  | disjIntroRight premise ih => exact .disjIntroRight ih
  | disjElim premise left right premiseIH leftIH rightIH =>
      exact .disjElim premiseIH leftIH rightIH
  | allIntro sort body premise ih => exact .allIntro sort body ih
  | allElim body term premise ih => exact .allElim body term ih
  | exIntro body term premise ih => exact .exIntro body term ih
  | exElim body goal premise branch premiseIH branchIH =>
      exact .exElim body goal premiseIH branchIH
  | eqRefl term => exact .eqRefl term
  | eqReplace equality slot premise equalityIH proofIH =>
      exact .eqReplace equalityIH slot proofIH
  | comp allowed producer consumer producerIH consumerIH =>
      exact .comp allowed producerIH consumerIH

/-- Embed a generated-data derivation with no recursive equations. -/
theorem ofGenerated {mode : RMode} {V : List S}
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : GeneratedDerives description mode H formula) :
    JointDerives family mode H formula := by
  induction proof with
  | core ordinary => exact ofDerives ordinary
  | induct motive cases target casesIH =>
      exact .induct motive (fun constructor => casesIH constructor) target

/-- Open a closed recursive equation at any displayed field and parameter
terms. The elimination order is the same as for ordinary R equations. -/
theorem openQuantifiedEquation {scope V : List S} {mode : RMode}
    {H : List (Form signature V)}
    (sigma : Sub signature scope V) (body : Form signature scope)
    {empty : Sub signature [] V}
    (proof : JointDerives family mode H
      (Form.subst empty (FunctionDefinition.quantifyEquation scope body))) :
    JointDerives family mode H (Form.subst sigma body) := by
  induction scope with
  | nil =>
      have same : empty = sigma := by
        funext sort entry
        cases entry
      rw [<- same]
      exact proof
  | cons sort rest induction =>
      let tail : Sub signature rest V := fun current entry =>
        sigma current (.tail sort entry)
      let head := sigma sort (.head sort)
      have outer := induction tail (.all sort body) proof
      have opened := JointDerives.allElim
        (Form.subst (Sub.lift sort tail) body) head outer
      unfold Form.openBinder at opened
      rw [Form.subst_comp] at opened
      have same : Sub.comp (Sub.head sort head) (Sub.lift sort tail) = sigma := by
        funext current entry
        cases entry with
        | head _ => rfl
        | tail _ older => exact Term.open_weaken sort head (tail current older)
      rw [same] at opened
      exact opened

/-- Transport reusable hypotheses by an occurrence-preserving map. -/
theorem transport {mode : RMode} {V : List S}
    {H K : List (Form signature V)} (map : HypothesisMap H K)
    {formula : Form signature V}
    (proof : JointDerives family mode H formula) :
    JointDerives family mode K formula := by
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
      exact .disjElim (premiseIH map) (leftIH (map.lift _))
        (rightIH (map.lift _))
  | allIntro sort body premise ih =>
      intro map
      exact .allIntro sort body
        (ih (HypothesisMap.rename (Ren.weaken sort) map))
  | allElim body term premise ih =>
      intro map
      exact .allElim body term (ih map)
  | exIntro body term premise ih =>
      intro map
      exact .exIntro body term (ih map)
  | exElim body goal premise branch premiseIH branchIH =>
      intro map
      exact .exElim body goal (premiseIH map)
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
  | equation index constructor =>
      intro _
      exact .equation index constructor
  | equationInstance index constructor fieldTerms parameterTerms =>
      intro _
      exact .equationInstance index constructor fieldTerms parameterTerms
  | induct motive cases target casesIH =>
      intro map
      exact .induct motive (fun constructor => casesIH constructor map) target
  | constructorClash left right different sameResult
      leftArguments rightArguments equality equalityIH =>
      intro map
      exact .constructorClash left right different sameResult
        leftArguments rightArguments (equalityIH map)
  | constructorInject constructor index leftArguments rightArguments
      equality equalityIH =>
      intro map
      exact .constructorInject constructor index leftArguments rightArguments
        (equalityIH map)

/-- Add one reusable hypothesis. -/
theorem weaken {mode : RMode} {V : List S}
    {H : List (Form signature V)} {formula extra : Form signature V}
    (proof : JointDerives family mode H formula) :
    JointDerives family mode (extra :: H) formula :=
  proof.transport (fun {_} member => .tail extra member)

/-- Permute reusable hypotheses. -/
theorem exchange {mode : RMode} {V : List S}
    {H K : List (Form signature V)} (perm : H.Perm K)
    {formula : Form signature V}
    (proof : JointDerives family mode H formula) :
    JointDerives family mode K formula :=
  proof.transport (fun {_} member => perm.mem_iff.mp member)

/-- Remove one duplicate reusable hypothesis. -/
theorem contract {mode : RMode} {V : List S}
    {H : List (Form signature V)} {duplicate formula : Form signature V}
    (proof : JointDerives family mode (duplicate :: duplicate :: H) formula) :
    JointDerives family mode (duplicate :: H) formula :=
  proof.transport (fun {_} member => by
    cases member with
    | head _ => exact .head _
    | tail _ inner =>
        cases inner with
        | head _ => exact .head _
        | tail _ older => exact .tail duplicate older)

/-- Rename every free variable in a joint derivation. -/
theorem rename {mode : RMode} {V W : List S} (rho : Ren V W)
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : JointDerives family mode H formula) :
    JointDerives family mode (Form.renameList rho H)
      (Form.rename rho formula) := by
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
  | exElim body goal premise branch premiseIH branchIH =>
      have reducedBranch := branchIH (Ren.lift _ rho)
      simp only [Form.renameList, Form.renameList_lift_weaken rho _,
        Form.rename_lift_weaken rho goal] at reducedBranch
      exact .exElim (Form.rename (Ren.lift _ rho) body)
        (Form.rename rho goal) (premiseIH rho) reducedBranch
  | eqRefl term => exact .eqRefl (Term.rename rho term)
  | eqReplace equality slot premise equalityIH proofIH =>
      have reducedProof := proofIH rho
      rw [Form.openBinder_rename rho _ slot] at reducedProof
      have result := eqReplace (equalityIH rho)
        (Form.rename (Ren.lift _ rho) slot) reducedProof
      rw [<- Form.openBinder_rename rho _ slot] at result
      exact result
  | comp allowed producer consumer producerIH consumerIH =>
      exact .comp allowed (producerIH rho) (consumerIH rho)
  | equation index constructor =>
      rw [(family.definition index).equationFormulaAt_rename rho constructor]
      exact .equation index constructor
  | equationInstance index constructor fieldTerms parameterTerms =>
      rw [(family.definition index).equationInstance_rename rho constructor
        fieldTerms parameterTerms]
      exact .equationInstance index constructor
        (fun field => Term.rename rho (fieldTerms field))
        (fun parameter => Term.rename rho (parameterTerms parameter))
  | induct motive cases target casesIH =>
      exact .induct
        (fun sort => Form.rename (Ren.lift sort rho) (motive sort))
        (fun constructor => by
          have reduced := casesIH constructor rho
          rw [Form.inductionCase_rename] at reduced
          exact reduced)
        target
  | constructorClash left right different sameResult
      leftArguments rightArguments equality equalityIH =>
      have reduced := equalityIH rho
      rw [Form.rename, Term.rename, Term.rename_cast sameResult] at reduced
      exact .constructorClash left right different sameResult
        (fun index => Term.rename rho (leftArguments index))
        (fun index => Term.rename rho (rightArguments index))
        reduced
  | constructorInject constructor index leftArguments rightArguments
      equality equalityIH =>
      exact .constructorInject constructor index
        (fun position => Term.rename rho (leftArguments position))
        (fun position => Term.rename rho (rightArguments position))
        (equalityIH rho)

/-- Substitute typed terms for every free variable in a joint derivation. -/
theorem subst {mode : RMode} {V W : List S}
    (sigma : Sub signature V W)
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : JointDerives family mode H formula) :
    JointDerives family mode (Form.substList sigma H)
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
  | exElim body goal premise branch premiseIH branchIH =>
      have reducedBranch := branchIH (Sub.lift _ sigma)
      simp only [Form.substList, Form.substList_lift_weaken sigma _,
        Form.subst_lift_weaken sigma goal] at reducedBranch
      exact .exElim (Form.subst (Sub.lift _ sigma) body)
        (Form.subst sigma goal) (premiseIH sigma) reducedBranch
  | eqRefl term => exact .eqRefl (Term.subst sigma term)
  | eqReplace equality slot premise equalityIH proofIH =>
      have reducedProof := proofIH sigma
      rw [Form.subst_open sigma _ slot] at reducedProof
      have result := eqReplace (equalityIH sigma)
        (Form.subst (Sub.lift _ sigma) slot) reducedProof
      rw [<- Form.subst_open sigma _ slot] at result
      exact result
  | comp allowed producer consumer producerIH consumerIH =>
      exact .comp allowed (producerIH sigma) (consumerIH sigma)
  | equation index constructor =>
      rw [(family.definition index).equationFormulaAt_subst sigma constructor]
      exact .equation index constructor
  | equationInstance index constructor fieldTerms parameterTerms =>
      rw [(family.definition index).equationInstance_subst sigma constructor
        fieldTerms parameterTerms]
      exact .equationInstance index constructor
        (fun field => Term.subst sigma (fieldTerms field))
        (fun parameter => Term.subst sigma (parameterTerms parameter))
  | induct motive cases target casesIH =>
      exact .induct
        (fun sort => Form.subst (Sub.lift sort sigma) (motive sort))
        (fun constructor => by
          have reduced := casesIH constructor sigma
          rw [Form.inductionCase_subst] at reduced
          exact reduced)
        target
  | constructorClash left right different sameResult
      leftArguments rightArguments equality equalityIH =>
      have reduced := equalityIH sigma
      rw [Form.subst, Term.subst, Term.subst_cast sameResult] at reduced
      exact .constructorClash left right different sameResult
        (fun index => Term.subst sigma (leftArguments index))
        (fun index => Term.subst sigma (rightArguments index))
        reduced
  | constructorInject constructor index leftArguments rightArguments
      equality equalityIH =>
      exact .constructorInject constructor index
        (fun position => Term.subst sigma (leftArguments position))
        (fun position => Term.subst sigma (rightArguments position))
        (equalityIH sigma)

/-- Semantic soundness of the finite joint judgment. One model and one
shared data realization interpret every definition in the family. -/
theorem soundness {mode : RMode} {V : List S}
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : JointDerives family mode H formula) :
    forall (model : KripkeModel S signature),
      JointRealization family model ->
      forall (world : model.frame.World) (environment : Env model V),
        Satisfies model world environment H ->
        Form.Forces model world environment formula := by
  induction proof with
  | hyp member =>
      intro model _ world environment satisfied
      exact satisfied _ member
  | falseElim premise ih =>
      intro model joint world environment satisfied
      exact False.elim (ih model joint world environment satisfied)
  | conjIntro left right leftIH rightIH =>
      intro model joint world environment satisfied
      exact And.intro (leftIH model joint world environment satisfied)
        (rightIH model joint world environment satisfied)
  | conjElimLeft premise ih =>
      intro model joint world environment satisfied
      exact (ih model joint world environment satisfied).1
  | conjElimRight premise ih =>
      intro model joint world environment satisfied
      exact (ih model joint world environment satisfied).2
  | impIntro premise ih =>
      intro model joint world environment satisfied future order antecedentHolds
      exact ih model joint future environment (by
        intro formula member
        cases member with
        | head _ => exact antecedentHolds
        | tail _ older =>
            exact Form.forces_mono formula world future environment order
              (satisfied formula older))
  | impElim function argument functionIH argumentIH =>
      intro model joint world environment satisfied
      exact functionIH model joint world environment satisfied world
        (model.frame.refl world)
        (argumentIH model joint world environment satisfied)
  | disjIntroLeft premise ih =>
      intro model joint world environment satisfied
      exact Or.inl (ih model joint world environment satisfied)
  | disjIntroRight premise ih =>
      intro model joint world environment satisfied
      exact Or.inr (ih model joint world environment satisfied)
  | disjElim premise left right premiseIH leftIH rightIH =>
      intro model joint world environment satisfied
      cases premiseIH model joint world environment satisfied with
      | inl leftHolds =>
          exact leftIH model joint world environment (by
            intro formula member
            cases member with
            | head _ => exact leftHolds
            | tail _ older => exact satisfied formula older)
      | inr rightHolds =>
          exact rightIH model joint world environment (by
            intro formula member
            cases member with
            | head _ => exact rightHolds
            | tail _ older => exact satisfied formula older)
  | allIntro sort body premise ih =>
      intro model joint world environment satisfied future order value
      exact ih model joint future (Env.extend environment value)
        (Satisfies.weaken_rename order satisfied)
  | allElim body term premise ih =>
      intro model joint world environment satisfied
      rw [Form.forces_open]
      exact ih model joint world environment satisfied world
        (model.frame.refl world) (Term.eval environment term)
  | exIntro body term premise ih =>
      intro model joint world environment satisfied
      exact Exists.intro (Term.eval environment term)
        ((Form.forces_open term world environment body).mp
          (ih model joint world environment satisfied))
  | exElim body goal premise branch premiseIH branchIH =>
      intro model joint world environment satisfied
      cases premiseIH model joint world environment satisfied with
      | intro witness bodyHolds =>
          exact (Form.forces_extend_rename_weaken world environment witness goal).mp
            (branchIH model joint world (Env.extend environment witness) (by
              intro formula member
              cases member with
              | head _ => exact bodyHolds
              | tail _ older =>
                  exact (Satisfies.weaken_rename
                    (model.frame.refl world) satisfied) formula older))
  | eqRefl term =>
      intro model _ world environment _
      rfl
  | eqReplace equality slot premise equalityIH proofIH =>
      intro model joint world environment satisfied
      have equalityValues := equalityIH model joint world environment satisfied
      have slotHolds : Form.Forces model world
          (Env.extend environment (Term.eval environment _)) slot :=
        (Form.forces_open _ world environment slot).mp
          (proofIH model joint world environment satisfied)
      rw [equalityValues] at slotHolds
      exact (Form.forces_open _ world environment slot).mpr slotHolds
  | comp _ producer consumer producerIH consumerIH =>
      intro model joint world environment satisfied
      exact consumerIH model joint world environment (by
        intro formula member
        cases member with
        | head _ => exact producerIH model joint world environment satisfied
        | tail _ older => exact satisfied formula older)
  | equation index constructor =>
      intro model joint world environment satisfied
      let formula := (family.definition index).equationFormula constructor
      have closed := FunctionDefinition.equationFormula_forces
        (family.definition index) (joint.equation index) constructor world
      have pulled : Form.Forces model world
          (Env.rename (fun sort entry => False.elim (Var.empty sort entry))
            environment) formula := by
        exact ((Form.forces_env_congr
          (Env.rename (fun sort entry => False.elim (Var.empty sort entry))
            environment)
          (Env.empty model)
          (by
            intro sort entry
            exact False.elim (Var.empty sort entry))
          world formula).mpr closed)
      exact (Form.forces_rename
        (fun sort entry => False.elim (Var.empty sort entry))
        world environment formula).mpr pulled
  | equationInstance index constructor fieldTerms parameterTerms =>
      intro model joint world environment satisfied
      let definition := family.definition index
      let realized := joint.equation index
      apply (Form.forces_subst
        (definition.instanceSub constructor fieldTerms parameterTerms)
        world environment (definition.equationBody constructor)).mpr
      unfold FunctionDefinition.instanceSub
      let fields := description.grammar.fields constructor
      let parameters := definition.plan.parameterSorts
      let children : (index : Fin fields.length) ->
          Data.Tree description.grammar fields[index] :=
        fun index => (realized.data.carrierEquiv fields[index]).toFun
          (Term.eval environment (fieldTerms index))
      let parameterEnvironment : TreeEnv description.grammar parameters :=
        fun sort entry => (realized.data.carrierEquiv sort).toFun
          (Term.eval environment (Sub.ofScope parameters parameterTerms sort entry))
      have holds := FunctionDefinition.forces_equationBody definition realized
        constructor children parameterEnvironment world
      have agreement := TreeEnv.subst_ofScope_appendTerms
        (description := description) realized.data fields parameters
        fieldTerms parameterTerms environment
      change Form.Forces model world
        (Env.subst (Sub.ofScope (fields ++ parameters)
          (Sub.appendTerms fields parameters fieldTerms parameterTerms))
          environment) (definition.equationBody constructor)
      rw [agreement]
      exact holds
  | induct motive cases target casesIH =>
      intro model joint world environment satisfied
      exact JointInduction.sound (family := family) motive
        (fun constructor => casesIH constructor) target
        model joint world environment satisfied
  | constructorClash left right different sameResult
      leftArguments rightArguments equality equalityIH =>
      intro model joint world environment satisfied
      have equalValues := equalityIH model joint world environment satisfied
      let realized := joint.data
      let leftSort := description.resultSort left
      let rightSort := description.resultSort right
      let leftApplication := Term.apply (signature := signature)
        (description.function left) leftArguments
      let rightApplication := Term.apply (signature := signature)
        (description.function right) rightArguments
      change Term.eval environment leftApplication =
        Term.eval environment
          (cast (congrArg (fun current => Term signature _ current) sameResult)
            rightApplication) at equalValues
      have rightCast := Term.eval_sortCast (signature := signature)
        sameResult environment rightApplication
      rw [rightCast] at equalValues
      have images := congrArg
        (realized.carrierEquiv leftSort).toFun equalValues
      rw [FunctionDefinition.carrierEquiv_cast_to realized sameResult
        (Term.eval environment rightApplication)] at images
      change (realized.carrierEquiv (description.resultSort left)).toFun
          (model.functionInterpretation (description.function left)
            (fun index => Term.eval environment (leftArguments index))) =
        cast (congrArg (Data.Tree description.grammar) sameResult)
          ((realized.carrierEquiv (description.resultSort right)).toFun
            (model.functionInterpretation (description.function right)
              (fun index => Term.eval environment (rightArguments index)))) at images
      rw [realized.constructor_agrees left
          (fun index => Term.eval environment (leftArguments index)),
        realized.constructor_agrees right
          (fun index => Term.eval environment (rightArguments index))] at images
      have tags := congrArg (Data.Tree.tag description.grammar) images
      let rightTree : Data.Tree description.grammar (description.resultSort right) :=
        Data.Tree.node (Subtype.mk right rfl)
          (fun index => (realized.carrierEquiv _).toFun
            (Term.eval environment (rightArguments index)))
      have rightCastTag := Data.Tree.tag_cast
        (grammar := description.grammar) sameResult rightTree
      rw [Data.Tree.tag_node, rightCastTag, Data.Tree.tag_node] at tags
      exact different (description.function_injective
        (signature.functionId_injective tags))
  | constructorInject constructor index leftArguments rightArguments
      equality equalityIH =>
      intro model joint world environment satisfied
      have equalValues := equalityIH model joint world environment satisfied
      change Term.eval environment
          (Term.apply (signature := signature)
            (description.function constructor.1) leftArguments) =
        Term.eval environment
          (Term.apply (signature := signature)
            (description.function constructor.1) rightArguments) at equalValues
      let realized := joint.data
      let sort := description.resultSort constructor.1
      have treeEq := congrArg (realized.carrierEquiv sort).toFun equalValues
      simp only [Term.eval] at treeEq
      rw [realized.constructor_agrees constructor.1
          (fun position => Term.eval environment (leftArguments position)),
        realized.constructor_agrees constructor.1
          (fun position => Term.eval environment (rightArguments position))] at treeEq
      have children := Data.Tree.children_equal (grammar := description.grammar) treeEq
      let fieldSort := (signature.functionArguments
        (description.function constructor.1))[index]
      let iso := realized.carrierEquiv fieldSort
      have childEq := congrFun children index
      change iso.toFun
          (Term.eval environment (leftArguments index)) =
        iso.toFun (Term.eval environment (rightArguments index)) at childEq
      have injected := congrArg iso.invFun childEq
      change iso.invFun
          (iso.toFun (Term.eval environment (leftArguments index))) =
        iso.invFun (iso.toFun (Term.eval environment (rightArguments index))) at injected
      rw [iso.left_inv, iso.left_inv] at injected
      exact injected

/-- A joint derivation of false is impossible in every model that realizes
the shared family. Consistency is therefore conditional on that explicit
realization, as for generated induction and single recursion. -/
theorem consistent {mode : RMode}
    (model : KripkeModel S signature)
    (joint : JointRealization family model)
    (world : model.frame.World)
    (proof : JointDerives family mode
      ([] : List (Form signature [])) (.false (V := []))) : False := by
  let environment : Env model [] := fun _ entry =>
    False.elim (Var.empty _ entry)
  exact soundness proof model joint world environment (by
    intro formula member
    cases member)

/-- Symmetry of equality in the joint judgment. -/
theorem eqSymm {mode : RMode} {V : List S}
    {H : List (Form signature V)} {sort : S}
    {left right : Term signature V sort}
    (equality : JointDerives family mode H (.eq left right)) :
    JointDerives family mode H (.eq right left) := by
  let slot : Form signature (sort :: V) :=
    .eq (.var (Var.head (V := V) sort))
      (Term.rename (Ren.weaken sort) left)
  rw [<- Derives.openBinder_eq_head right left]
  refine .eqReplace equality slot ?_
  rw [Derives.openBinder_eq_head left left]
  exact .eqRefl left

/-- Transitivity of equality in the joint judgment. -/
theorem eqTrans {mode : RMode} {V : List S}
    {H : List (Form signature V)} {sort : S}
    {left middle right : Term signature V sort}
    (first : JointDerives family mode H (.eq left middle))
    (second : JointDerives family mode H (.eq middle right)) :
    JointDerives family mode H (.eq left right) := by
  let slot : Form signature (sort :: V) :=
    .eq (Term.rename (Ren.weaken sort) left)
      (.var (Var.head (V := V) sort))
  rw [<- Derives.openBinder_eq_tail left right]
  refine .eqReplace second slot ?_
  rw [Derives.openBinder_eq_tail left middle]
  exact first

/-- Equality replacement beneath any one-hole joint term context. -/
theorem eqCongr {mode : RMode} {V : List S}
    {H : List (Form signature V)} {sort result : S}
    (context : Term signature (sort :: V) result)
    {left right : Term signature V sort}
    (equality : JointDerives family mode H (.eq left right)) :
    JointDerives family mode H
      (.eq (Term.openBinder left context)
        (Term.openBinder right context)) := by
  let openedLeft := Term.openBinder left context
  let slot : Form signature (sort :: V) :=
    .eq (Term.rename (Ren.weaken sort) openedLeft) context
  have start : JointDerives family mode H (Form.openBinder left slot) := by
    change JointDerives family mode H
      (.eq (Term.openBinder left (Term.rename (Ren.weaken sort) openedLeft))
        (Term.openBinder left context))
    rw [Term.open_weaken]
    exact .eqRefl openedLeft
  have result := JointDerives.eqReplace equality slot start
  unfold Form.openBinder at result
  change JointDerives family mode H
    (.eq (Term.subst (Sub.head sort right)
      (Term.rename (Ren.weaken sort) openedLeft))
      (Term.openBinder right context)) at result
  have first : Term.subst (Sub.head sort right)
      (Term.rename (Ren.weaken sort) openedLeft) = openedLeft :=
    Term.open_weaken sort right openedLeft
  rw [first] at result
  exact result

/-- Free proofs for every reusable hypothesis occurrence. -/
abbrev Providers {V : List S} (H K : List (Form signature V)) : Prop :=
  forall {formula : Form signature V}, List.Mem formula H ->
    JointDerives family .free K formula

theorem providers_cons {V : List S} {H K : List (Form signature V)}
    {extra : Form signature V} (providers : Providers (family := family) H K) :
    Providers (family := family) (extra :: H) (extra :: K) := by
  intro formula member
  cases member with
  | head _ => exact .hyp (List.Mem.head _)
  | tail _ older => exact (providers older).weaken

theorem providers_rename {family : DefinitionFamily description rank}
    {V W : List S} (rho : Ren V W)
    {H K : List (Form signature V)} (providers : Providers (family := family) H K) :
    Providers (family := family) (Form.renameList rho H)
      (Form.renameList rho K) := by
  intro formula member
  cases (Form.mem_renameList_iff rho H formula).mp member with
  | intro source rest =>
      cases rest with
      | intro sourceMember equality =>
          rw [<- equality]
          exact (providers sourceMember).rename rho

/-- Simultaneous substitution of free joint derivations for reusable
hypotheses. This is the proof-theoretic cut step for the joint judgment. -/
theorem substituteFree {V : List S} {H K : List (Form signature V)}
    {formula : Form signature V}
    (consumer : JointDerives family .free H formula)
    (providers : Providers (family := family) H K) :
    JointDerives family .free K formula := by
  revert providers
  induction consumer with
  | hyp member =>
      intro providers
      exact providers member
  | falseElim premise ih =>
      intro providers
      exact .falseElim (ih providers)
  | conjIntro left right leftIH rightIH =>
      intro providers
      exact .conjIntro (leftIH providers) (rightIH providers)
  | conjElimLeft premise ih =>
      intro providers
      exact .conjElimLeft (ih providers)
  | conjElimRight premise ih =>
      intro providers
      exact .conjElimRight (ih providers)
  | impIntro premise ih =>
      intro providers
      exact .impIntro (ih (providers_cons providers))
  | impElim function argument functionIH argumentIH =>
      intro providers
      exact .impElim (functionIH providers) (argumentIH providers)
  | disjIntroLeft premise ih =>
      intro providers
      exact .disjIntroLeft (ih providers)
  | disjIntroRight premise ih =>
      intro providers
      exact .disjIntroRight (ih providers)
  | disjElim premise left right premiseIH leftIH rightIH =>
      intro providers
      exact .disjElim (premiseIH providers)
        (leftIH (providers_cons providers))
        (rightIH (providers_cons providers))
  | allIntro sort body premise ih =>
      intro providers
      exact .allIntro sort body
        (ih (providers_rename (Ren.weaken sort) providers))
  | allElim body term premise ih =>
      intro providers
      exact .allElim body term (ih providers)
  | exIntro body term premise ih =>
      intro providers
      exact .exIntro body term (ih providers)
  | exElim body target premise branch premiseIH branchIH =>
      intro providers
      have branchProviders : Providers (family := family)
          (body :: Form.renameList (Ren.weaken _) _)
          (body :: Form.renameList (Ren.weaken _) K) :=
        providers_cons (providers_rename (Ren.weaken _) providers)
      exact .exElim body target (premiseIH providers)
        (branchIH branchProviders)
  | eqRefl term =>
      intro _
      exact .eqRefl term
  | eqReplace equality slot premise equalityIH proofIH =>
      intro providers
      exact .eqReplace (equalityIH providers) slot (proofIH providers)
  | equation index constructor =>
      intro _
      exact .equation index constructor
  | equationInstance index constructor fieldTerms parameterTerms =>
      intro _
      exact .equationInstance index constructor fieldTerms parameterTerms
  | induct motive cases target casesIH =>
      intro providers
      exact .induct motive
        (fun constructor => casesIH constructor providers) target
  | comp allowed _ _ _ _ =>
      cases allowed
  | constructorClash left right different sameResult
      leftArguments rightArguments equality equalityIH =>
      intro providers
      exact .constructorClash left right different sameResult
        leftArguments rightArguments (equalityIH providers)
  | constructorInject constructor index leftArguments rightArguments
      equality equalityIH =>
      intro providers
      exact .constructorInject constructor index leftArguments rightArguments
        (equalityIH providers)

/-- Discharge one reusable hypothesis using a free joint proof. -/
theorem cutAdmissible {V : List S} {H : List (Form signature V)}
    {cut formula : Form signature V}
    (producer : JointDerives family .free H cut)
    (consumer : JointDerives family .free (cut :: H) formula) :
    JointDerives family .free H formula :=
  substituteFree consumer (fun member => by
    cases member with
    | head _ => exact producer
    | tail _ older => exact .hyp older)

/-- Every full joint derivation has a cut-free joint derivation. Explicit
composition is removed by simultaneous proof substitution; equation and
induction rules are preserved unchanged. -/
theorem eliminateCuts {V : List S} {H : List (Form signature V)}
    {formula : Form signature V}
    (proof : JointDerives family .full H formula) :
    JointDerives family .free H formula := by
  induction proof with
  | hyp member => exact .hyp member
  | falseElim premise ih => exact .falseElim ih
  | conjIntro left right leftIH rightIH => exact .conjIntro leftIH rightIH
  | conjElimLeft premise ih => exact .conjElimLeft ih
  | conjElimRight premise ih => exact .conjElimRight ih
  | impIntro premise ih => exact .impIntro ih
  | impElim function argument functionIH argumentIH =>
      exact .impElim functionIH argumentIH
  | disjIntroLeft premise ih => exact .disjIntroLeft ih
  | disjIntroRight premise ih => exact .disjIntroRight ih
  | disjElim premise left right premiseIH leftIH rightIH =>
      exact .disjElim premiseIH leftIH rightIH
  | allIntro sort body premise ih => exact .allIntro sort body ih
  | allElim body term premise ih => exact .allElim body term ih
  | exIntro body term premise ih => exact .exIntro body term ih
  | exElim body target premise branch premiseIH branchIH =>
      exact .exElim body target premiseIH branchIH
  | eqRefl term => exact .eqRefl term
  | eqReplace equality slot premise equalityIH proofIH =>
      exact .eqReplace equalityIH slot proofIH
  | comp _ producer consumer producerIH consumerIH =>
      exact substituteFree consumerIH (fun member => by
        cases member with
        | head _ => exact producerIH
        | tail _ older => exact .hyp older)
  | equation index constructor => exact .equation index constructor
  | equationInstance index constructor fieldTerms parameterTerms =>
      exact .equationInstance index constructor fieldTerms parameterTerms
  | induct motive cases target casesIH =>
      exact .induct motive (fun constructor => casesIH constructor) target
  | constructorClash left right different sameResult
      leftArguments rightArguments equality equalityIH =>
      exact .constructorClash left right different sameResult
        leftArguments rightArguments equalityIH
  | constructorInject constructor index leftArguments rightArguments
      equality equalityIH =>
      exact .constructorInject constructor index leftArguments rightArguments
        equalityIH

/-- Embed a cut-free joint derivation into full mode without adding a cut. -/
theorem embedFree {V : List S} {H : List (Form signature V)}
    {formula : Form signature V}
    (proof : JointDerives family .free H formula) :
    JointDerives family .full H formula := by
  induction proof with
  | hyp member => exact .hyp member
  | falseElim premise ih => exact .falseElim ih
  | conjIntro left right leftIH rightIH => exact .conjIntro leftIH rightIH
  | conjElimLeft premise ih => exact .conjElimLeft ih
  | conjElimRight premise ih => exact .conjElimRight ih
  | impIntro premise ih => exact .impIntro ih
  | impElim function argument functionIH argumentIH =>
      exact .impElim functionIH argumentIH
  | disjIntroLeft premise ih => exact .disjIntroLeft ih
  | disjIntroRight premise ih => exact .disjIntroRight ih
  | disjElim premise left right premiseIH leftIH rightIH =>
      exact .disjElim premiseIH leftIH rightIH
  | allIntro sort body premise ih => exact .allIntro sort body ih
  | allElim body term premise ih => exact .allElim body term ih
  | exIntro body term premise ih => exact .exIntro body term ih
  | exElim body target premise branch premiseIH branchIH =>
      exact .exElim body target premiseIH branchIH
  | eqRefl term => exact .eqRefl term
  | eqReplace equality slot premise equalityIH proofIH =>
      exact .eqReplace equalityIH slot proofIH
  | comp allowed _ _ _ _ => cases allowed
  | equation index constructor => exact .equation index constructor
  | equationInstance index constructor fieldTerms parameterTerms =>
      exact .equationInstance index constructor fieldTerms parameterTerms
  | induct motive cases target casesIH =>
      exact .induct motive (fun constructor => casesIH constructor) target
  | constructorClash left right different sameResult
      leftArguments rightArguments equality equalityIH =>
      exact .constructorClash left right different sameResult
        leftArguments rightArguments equalityIH
  | constructorInject constructor index leftArguments rightArguments
      equality equalityIH =>
      exact .constructorInject constructor index leftArguments rightArguments
        equalityIH

private theorem mapEquation {source target : DefinitionFamily description rank}
    {mode : RMode} {V : List S} {H : List (Form signature V)}
    (indexMap : source.Index -> target.Index)
    (sameDefinition : forall index,
      target.definition (indexMap index) = source.definition index)
    (index : source.Index)
    (constructor : description.ConstructorAt
      (source.definition index).recursiveSort) :
    JointDerives target mode H
      ((source.definition index).equationFormulaAt V constructor) := by
  let targetConstructor : description.ConstructorAt
      (target.definition (indexMap index)).recursiveSort :=
    cast (congrArg
      (fun definition : FunctionDefinition description =>
        description.ConstructorAt definition.recursiveSort)
      (sameDefinition index).symm) constructor
  let targetState : Sigma (fun definition : FunctionDefinition description =>
      description.ConstructorAt definition.recursiveSort) :=
    Sigma.mk (target.definition (indexMap index)) targetConstructor
  let sourceState : Sigma (fun definition : FunctionDefinition description =>
      description.ConstructorAt definition.recursiveSort) :=
    Sigma.mk (source.definition index) constructor
  have sameState : targetState = sourceState := by
    refine Sigma.ext (sameDefinition index) ?_
    simpa only [targetState, sourceState, targetConstructor] using
      (cast_heq (congrArg
        (fun definition : FunctionDefinition description =>
          description.ConstructorAt definition.recursiveSort)
        (sameDefinition index).symm) constructor)
  let targetProof : JointDerives target mode H
      (targetState.1.equationFormulaAt V targetState.2) :=
    .equation (indexMap index) targetConstructor
  rw [sameState] at targetProof
  exact targetProof

/-- Reindex the definitions of a joint theory along an injective-on-symbols
family map.  The definition equations are transported literally; no model
or semantic assumption is used. -/
theorem mapFamily {source target : DefinitionFamily description rank}
    {mode : RMode} {V : List S} {H : List (Form signature V)}
    {formula : Form signature V}
    (indexMap : source.Index -> target.Index)
    (sameDefinition : forall index,
      target.definition (indexMap index) = source.definition index)
    (proof : JointDerives source mode H formula) :
    JointDerives target mode H formula := by
  induction proof with
  | hyp member => exact .hyp member
  | falseElim premise ih => exact .falseElim ih
  | conjIntro left right leftIH rightIH => exact .conjIntro leftIH rightIH
  | conjElimLeft premise ih => exact .conjElimLeft ih
  | conjElimRight premise ih => exact .conjElimRight ih
  | impIntro premise ih => exact .impIntro ih
  | impElim function argument functionIH argumentIH =>
      exact .impElim functionIH argumentIH
  | disjIntroLeft premise ih => exact .disjIntroLeft ih
  | disjIntroRight premise ih => exact .disjIntroRight ih
  | disjElim premise left right premiseIH leftIH rightIH =>
      exact .disjElim premiseIH leftIH rightIH
  | allIntro sort body premise ih => exact .allIntro sort body ih
  | allElim body term premise ih => exact .allElim body term ih
  | exIntro body term premise ih => exact .exIntro body term ih
  | exElim body target premise branch premiseIH branchIH =>
      exact .exElim body target premiseIH branchIH
  | eqRefl term => exact .eqRefl term
  | eqReplace equality slot premise equalityIH proofIH =>
      exact .eqReplace equalityIH slot proofIH
  | comp allowed producer consumer producerIH consumerIH =>
      exact .comp allowed producerIH consumerIH
  | equation index constructor =>
      exact mapEquation indexMap sameDefinition index constructor
  | equationInstance index constructor fieldTerms parameterTerms =>
      let definition := source.definition index
      let sigma := definition.instanceSub constructor fieldTerms parameterTerms
      refine JointDerives.openQuantifiedEquation (family := target)
        (empty := fun sort entry => False.elim (Var.empty sort entry)) sigma
        (definition.equationBody constructor) ?_
      simpa only [FunctionDefinition.equationFormulaAt,
        FunctionDefinition.equationFormula, Form.rename_empty_eq_subst_empty]
        using mapEquation indexMap sameDefinition index constructor
  | induct motive cases target casesIH =>
      exact .induct motive (fun constructor => casesIH constructor) target
  | constructorClash left right different sameResult
      leftArguments rightArguments equality equalityIH =>
      exact .constructorClash left right different sameResult
        leftArguments rightArguments equalityIH
  | constructorInject constructor index leftArguments rightArguments
      equality equalityIH =>
      exact .constructorInject constructor index leftArguments rightArguments
        equalityIH

end JointDerives

end Logic.Reasoning
