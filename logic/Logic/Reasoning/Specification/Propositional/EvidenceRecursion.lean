import Logic.Reasoning.Specification.Propositional.PermutationJoint

/-! Checked unary definitions for the selection and partition evidence sorts.
They use the same generated-data grammar, rank and tree model as the
permutation passes, but their constructors are disjoint from `.witness`. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory

abbrev selectionSourcePlan :
    @ArgumentPlan Kind sig Fn.selectionSource .selection where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := rfl
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have bound := index.isLt
    have lengthEq : (sig.functionArguments Fn.selectionSource).length = 1 := rfl
    omega
  role_sorted := by intro index parameter selected; exact Fin.elim0 parameter
  parameterArgument := fun parameter => Fin.elim0 parameter
  role_parameter := fun parameter => Fin.elim0 parameter
  role_injective := by
    intro left right parameter leftRole rightRole
    exact Fin.elim0 parameter

abbrev selectionSelectedPlan :
    @ArgumentPlan Kind sig Fn.selectionSelected .selection where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := rfl
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have bound := index.isLt
    have lengthEq : (sig.functionArguments Fn.selectionSelected).length = 1 := rfl
    omega
  role_sorted := by intro index parameter selected; exact Fin.elim0 parameter
  parameterArgument := fun parameter => Fin.elim0 parameter
  role_parameter := fun parameter => Fin.elim0 parameter
  role_injective := by
    intro left right parameter leftRole rightRole
    exact Fin.elim0 parameter

abbrev selectionResidualPlan :
    @ArgumentPlan Kind sig Fn.selectionResidual .selection where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := rfl
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have bound := index.isLt
    have lengthEq : (sig.functionArguments Fn.selectionResidual).length = 1 := rfl
    omega
  role_sorted := by intro index parameter selected; exact Fin.elim0 parameter
  parameterArgument := fun parameter => Fin.elim0 parameter
  role_parameter := fun parameter => Fin.elim0 parameter
  role_injective := by
    intro left right parameter leftRole rightRole
    exact Fin.elim0 parameter

abbrev partitionSourcePlan :
    @ArgumentPlan Kind sig Fn.partitionSource .partition where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := rfl
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have bound := index.isLt
    have lengthEq : (sig.functionArguments Fn.partitionSource).length = 1 := rfl
    omega
  role_sorted := by intro index parameter selected; exact Fin.elim0 parameter
  parameterArgument := fun parameter => Fin.elim0 parameter
  role_parameter := fun parameter => Fin.elim0 parameter
  role_injective := by
    intro left right parameter leftRole rightRole
    exact Fin.elim0 parameter

abbrev partitionLeftPlan :
    @ArgumentPlan Kind sig Fn.partitionLeft .partition where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := rfl
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have bound := index.isLt
    have lengthEq : (sig.functionArguments Fn.partitionLeft).length = 1 := rfl
    omega
  role_sorted := by intro index parameter selected; exact Fin.elim0 parameter
  parameterArgument := fun parameter => Fin.elim0 parameter
  role_parameter := fun parameter => Fin.elim0 parameter
  role_injective := by
    intro left right parameter leftRole rightRole
    exact Fin.elim0 parameter

abbrev partitionRightPlan :
    @ArgumentPlan Kind sig Fn.partitionRight .partition where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := rfl
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have bound := index.isLt
    have lengthEq : (sig.functionArguments Fn.partitionRight).length = 1 := rfl
    omega
  role_sorted := by intro index parameter selected; exact Fin.elim0 parameter
  parameterArgument := fun parameter => Fin.elim0 parameter
  role_parameter := fun parameter => Fin.elim0 parameter
  role_injective := by
    intro left right parameter leftRole rightRole
    exact Fin.elim0 parameter

def callSelectionSource {V : List Kind}
    (selection : Term sig V .selection) : Term sig V ctx :=
  Term.apply (signature := sig) Fn.selectionSource
    (fun | Fin.mk 0 _ => selection)

def callSelectionSelected {V : List Kind}
    (selection : Term sig V .selection) : Term sig V item :=
  Term.apply (signature := sig) Fn.selectionSelected
    (fun | Fin.mk 0 _ => selection)

def callSelectionResidual {V : List Kind}
    (selection : Term sig V .selection) : Term sig V ctx :=
  Term.apply (signature := sig) Fn.selectionResidual
    (fun | Fin.mk 0 _ => selection)

def callPartitionSource {V : List Kind}
    (partition : Term sig V .partition) : Term sig V ctx :=
  Term.apply (signature := sig) Fn.partitionSource
    (fun | Fin.mk 0 _ => partition)

def callPartitionLeft {V : List Kind}
    (partition : Term sig V .partition) : Term sig V ctx :=
  Term.apply (signature := sig) Fn.partitionLeft
    (fun | Fin.mk 0 _ => partition)

def callPartitionRight {V : List Kind}
    (partition : Term sig V .partition) : Term sig V ctx :=
  Term.apply (signature := sig) Fn.partitionRight
    (fun | Fin.mk 0 _ => partition)

def selectionSourceRhs (c : grammar.ConstructorAt .selection) :
    Term sig (grammar.grammar.fields c ++ []) ctx :=
  match c with
  | Subtype.mk .selectHere _ =>
      cons (field [item, ctx] 0) (field [item, ctx] 1)
  | Subtype.mk .selectThere _ =>
      cons (field [item, .selection] 0)
        (callSelectionSource (field [item, .selection] 1))

def selectionSelectedRhs (c : grammar.ConstructorAt .selection) :
    Term sig (grammar.grammar.fields c ++ []) item :=
  match c with
  | Subtype.mk .selectHere _ => field [item, ctx] 0
  | Subtype.mk .selectThere _ =>
      callSelectionSelected (field [item, .selection] 1)

def selectionResidualRhs (c : grammar.ConstructorAt .selection) :
    Term sig (grammar.grammar.fields c ++ []) ctx :=
  match c with
  | Subtype.mk .selectHere _ => field [item, ctx] 1
  | Subtype.mk .selectThere _ =>
      cons (field [item, .selection] 0)
        (callSelectionResidual (field [item, .selection] 1))

def partitionSourceRhs (c : grammar.ConstructorAt .partition) :
    Term sig (grammar.grammar.fields c ++ []) ctx :=
  match c with
  | Subtype.mk .partEmpty _ => nil
  | Subtype.mk .partLeft _ =>
      cons (field [item, .partition] 0)
        (callPartitionSource (field [item, .partition] 1))
  | Subtype.mk .partRight _ =>
      cons (field [item, .partition] 0)
        (callPartitionSource (field [item, .partition] 1))

def partitionLeftRhs (c : grammar.ConstructorAt .partition) :
    Term sig (grammar.grammar.fields c ++ []) ctx :=
  match c with
  | Subtype.mk .partEmpty _ => nil
  | Subtype.mk .partLeft _ =>
      cons (field [item, .partition] 0)
        (callPartitionLeft (field [item, .partition] 1))
  | Subtype.mk .partRight _ =>
      callPartitionLeft (field [item, .partition] 1)

def partitionRightRhs (c : grammar.ConstructorAt .partition) :
    Term sig (grammar.grammar.fields c ++ []) ctx :=
  match c with
  | Subtype.mk .partEmpty _ => nil
  | Subtype.mk .partLeft _ =>
      callPartitionRight (field [item, .partition] 1)
  | Subtype.mk .partRight _ =>
      cons (field [item, .partition] 0)
        (callPartitionRight (field [item, .partition] 1))

abbrev selectionSourceDefinition : FunctionDefinition grammar where
  function := Fn.selectionSource
  recursiveSort := .selection
  plan := selectionSourcePlan
  equation := fun constructor => { right := selectionSourceRhs constructor }

abbrev selectionSelectedDefinition : FunctionDefinition grammar where
  function := Fn.selectionSelected
  recursiveSort := .selection
  plan := selectionSelectedPlan
  equation := fun constructor => { right := selectionSelectedRhs constructor }

abbrev selectionResidualDefinition : FunctionDefinition grammar where
  function := Fn.selectionResidual
  recursiveSort := .selection
  plan := selectionResidualPlan
  equation := fun constructor => { right := selectionResidualRhs constructor }

abbrev partitionSourceDefinition : FunctionDefinition grammar where
  function := Fn.partitionSource
  recursiveSort := .partition
  plan := partitionSourcePlan
  equation := fun constructor => { right := partitionSourceRhs constructor }

abbrev partitionLeftDefinition : FunctionDefinition grammar where
  function := Fn.partitionLeft
  recursiveSort := .partition
  plan := partitionLeftPlan
  equation := fun constructor => { right := partitionLeftRhs constructor }

abbrev partitionRightDefinition : FunctionDefinition grammar where
  function := Fn.partitionRight
  recursiveSort := .partition
  plan := partitionRightPlan
  equation := fun constructor => { right := partitionRightRhs constructor }

local macro "evidenceStrictBody" : tactic =>
  `(tactic| (
    repeat' first
      | exact .var _
      | refine .self _ ?_
          { index := (1 : Fin 2), sameSort := rfl, term_eq := rfl }
      | refine .other (by intro equal; cases equal) _ ?_
      | exact at0
      | refine at1 ?_
      | refine at2 ?_ ?_
  ))

local macro "evidenceOrderedBody" sort:term : tactic =>
  `(tactic| (
    repeat' first
      | exact .var _
      | refine .self (sort := $sort) _ ?_
      | refine .other (sort := $sort) (by intro equal; cases equal) (by decide) _ ?_
      | exact at0
      | refine at1 ?_
      | refine at2 ?_ ?_
  ))

theorem selectionSourceHeadDisjoint (node : Node) :
    (selectionSourceDefinition.function = grammar.function node) -> False := by
  intro equal
  cases equal

theorem selectionSelectedHeadDisjoint (node : Node) :
    (selectionSelectedDefinition.function = grammar.function node) -> False := by
  intro equal
  cases equal

theorem selectionResidualHeadDisjoint (node : Node) :
    (selectionResidualDefinition.function = grammar.function node) -> False := by
  intro equal
  cases equal

theorem partitionSourceHeadDisjoint (node : Node) :
    (partitionSourceDefinition.function = grammar.function node) -> False := by
  intro equal
  cases equal

theorem partitionLeftHeadDisjoint (node : Node) :
    (partitionLeftDefinition.function = grammar.function node) -> False := by
  intro equal
  cases equal

theorem partitionRightHeadDisjoint (node : Node) :
    (partitionRightDefinition.function = grammar.function node) -> False := by
  intro equal
  cases equal

def selectionSourceChecked : CheckedDefinition rank selectionSourceDefinition where
  strict := {
    strict := by
      intro constructor
      cases constructor with
      | mk node result =>
          cases node <;> cases result <;> evidenceStrictBody
  }
  ordered := by
    intro constructor
    cases constructor with
    | mk node result =>
        dsimp only [selectionSourceDefinition, selectionSourceRhs]
        cases node <;> cases result <;> simp only [callSelectionSource, cons] <;> evidenceOrderedBody ctx

def selectionSelectedChecked : CheckedDefinition rank selectionSelectedDefinition where
  strict := {
    strict := by
      intro constructor
      cases constructor with
      | mk node result =>
          cases node <;> cases result <;> evidenceStrictBody
  }
  ordered := by
    intro constructor
    cases constructor with
    | mk node result =>
        dsimp only [selectionSelectedDefinition, selectionSelectedRhs]
        cases node <;> cases result <;> simp only [callSelectionSelected] <;> evidenceOrderedBody item

def selectionResidualChecked : CheckedDefinition rank selectionResidualDefinition where
  strict := {
    strict := by
      intro constructor
      cases constructor with
      | mk node result =>
          cases node <;> cases result <;> evidenceStrictBody
  }
  ordered := by
    intro constructor
    cases constructor with
    | mk node result =>
        dsimp only [selectionResidualDefinition, selectionResidualRhs]
        cases node <;> cases result <;> simp only [callSelectionResidual, cons] <;> evidenceOrderedBody ctx

def partitionSourceChecked : CheckedDefinition rank partitionSourceDefinition where
  strict := {
    strict := by
      intro constructor
      cases constructor with
      | mk node result =>
          cases node <;> cases result <;> evidenceStrictBody
  }
  ordered := by
    intro constructor
    cases constructor with
    | mk node result =>
        dsimp only [partitionSourceDefinition, partitionSourceRhs]
        cases node <;> cases result <;> simp only [callPartitionSource, cons, nil] <;> evidenceOrderedBody ctx

def partitionLeftChecked : CheckedDefinition rank partitionLeftDefinition where
  strict := {
    strict := by
      intro constructor
      cases constructor with
      | mk node result =>
          cases node <;> cases result <;> evidenceStrictBody
  }
  ordered := by
    intro constructor
    cases constructor with
    | mk node result =>
        dsimp only [partitionLeftDefinition, partitionLeftRhs]
        cases node <;> cases result <;> simp only [callPartitionLeft, cons] <;> evidenceOrderedBody ctx

def partitionRightChecked : CheckedDefinition rank partitionRightDefinition where
  strict := {
    strict := by
      intro constructor
      cases constructor with
      | mk node result =>
          cases node <;> cases result <;> evidenceStrictBody
  }
  ordered := by
    intro constructor
    cases constructor with
    | mk node result =>
        dsimp only [partitionRightDefinition, partitionRightRhs]
        cases node <;> cases result <;> simp only [callPartitionRight, cons] <;> evidenceOrderedBody ctx

@[simp] theorem selectionSourceTree_here
    (result : grammar.resultSort .selectHere = selectionSourceDefinition.recursiveSort)
    (children : (index : Fin (grammar.grammar.fields
      { val := .selectHere, property := result }).length) ->
      Data.Tree grammar.grammar
        (grammar.grammar.fields { val := .selectHere, property := result })[index]) :
    selectionSourceTree (.node { val := .selectHere, property := result } children) =
      treeCons (children 0) (children 1) := by
  cases result
  conv => lhs; unfold selectionSourceTree

@[simp] theorem selectionSourceTree_there
    (result : grammar.resultSort .selectThere = selectionSourceDefinition.recursiveSort)
    (children : (index : Fin (grammar.grammar.fields
      { val := .selectThere, property := result }).length) ->
      Data.Tree grammar.grammar
        (grammar.grammar.fields { val := .selectThere, property := result })[index]) :
    selectionSourceTree (.node { val := .selectThere, property := result } children) =
      treeCons (children 0) (selectionSourceTree (children 1)) := by
  cases result
  conv => lhs; unfold selectionSourceTree


end Logic.Reasoning.Specification.Propositional.PermutationTheory
