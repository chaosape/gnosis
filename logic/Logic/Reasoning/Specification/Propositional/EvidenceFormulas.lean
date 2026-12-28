import Logic.Reasoning.Specification.Propositional.EvidenceJoint

/-! Exact selection and ordered-partition relations over the extended finite
family. These formulas mention total projection functions only at their own
evidence sort, so unrelated constructors cannot be accepted. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory

def selectionSourceIndex : evidenceFamily.Index := Fin.mk 10 (by decide)
def selectionSelectedIndex : evidenceFamily.Index := Fin.mk 11 (by decide)
def selectionResidualIndex : evidenceFamily.Index := Fin.mk 12 (by decide)
def partitionSourceIndex : evidenceFamily.Index := Fin.mk 13 (by decide)
def partitionLeftIndex : evidenceFamily.Index := Fin.mk 14 (by decide)
def partitionRightIndex : evidenceFamily.Index := Fin.mk 15 (by decide)

theorem evidenceFamily_definition_selectionSource :
    evidenceFamily.definition selectionSourceIndex = selectionSourceDefinition := by
  change evidenceFamilyDefinition (Fin.mk 10 (by decide)) = selectionSourceDefinition
  unfold evidenceFamilyDefinition
  rfl

theorem evidenceFamily_definition_selectionSelected :
    evidenceFamily.definition selectionSelectedIndex = selectionSelectedDefinition := by
  change evidenceFamilyDefinition (Fin.mk 11 (by decide)) = selectionSelectedDefinition
  unfold evidenceFamilyDefinition
  rfl

theorem evidenceFamily_definition_selectionResidual :
    evidenceFamily.definition selectionResidualIndex = selectionResidualDefinition := by
  change evidenceFamilyDefinition (Fin.mk 12 (by decide)) = selectionResidualDefinition
  unfold evidenceFamilyDefinition
  rfl

theorem evidenceFamily_definition_partitionSource :
    evidenceFamily.definition partitionSourceIndex = partitionSourceDefinition := by
  change evidenceFamilyDefinition (Fin.mk 13 (by decide)) = partitionSourceDefinition
  unfold evidenceFamilyDefinition
  rfl

theorem evidenceFamily_definition_partitionLeft :
    evidenceFamily.definition partitionLeftIndex = partitionLeftDefinition := by
  change evidenceFamilyDefinition (Fin.mk 14 (by decide)) = partitionLeftDefinition
  unfold evidenceFamilyDefinition
  rfl

theorem evidenceFamily_definition_partitionRight :
    evidenceFamily.definition partitionRightIndex = partitionRightDefinition := by
  change evidenceFamilyDefinition (Fin.mk 15 (by decide)) = partitionRightDefinition
  unfold evidenceFamilyDefinition
  rfl

def selectionSourceAt {V : List Kind} (w : Expr V .selection) : Expr V ctx :=
  .apply (signature := sig) Fn.selectionSource (fun | Fin.mk 0 _ => w)

def selectionSelectedAt {V : List Kind} (w : Expr V .selection) : Expr V item :=
  .apply (signature := sig) Fn.selectionSelected (fun | Fin.mk 0 _ => w)

def selectionResidualAt {V : List Kind} (w : Expr V .selection) : Expr V ctx :=
  .apply (signature := sig) Fn.selectionResidual (fun | Fin.mk 0 _ => w)

def partitionSourceAt {V : List Kind} (w : Expr V .partition) : Expr V ctx :=
  .apply (signature := sig) Fn.partitionSource (fun | Fin.mk 0 _ => w)

def partitionLeftAt {V : List Kind} (w : Expr V .partition) : Expr V ctx :=
  .apply (signature := sig) Fn.partitionLeft (fun | Fin.mk 0 _ => w)

def partitionRightAt {V : List Kind} (w : Expr V .partition) : Expr V ctx :=
  .apply (signature := sig) Fn.partitionRight (fun | Fin.mk 0 _ => w)

def selectBody {V : List Kind} (a : Expr V item)
    (source residual : Expr V ctx) : Form sig (.selection :: V) :=
  let w : Expr (.selection :: V) .selection := .var (.head (V := V) .selection)
  .conj (.eq (selectionSelectedAt w) (Term.rename (Ren.weaken .selection) a))
    (.conj (.eq (selectionSourceAt w) (Term.rename (Ren.weaken .selection) source))
      (.eq (selectionResidualAt w) (Term.rename (Ren.weaken .selection) residual)))

/-- One displayed occurrence of `a` is selected from `source`, leaving
`residual` in the original order. -/
def select {V : List Kind} (a : Expr V item)
    (source residual : Expr V ctx) : Form sig V :=
  .ex .selection (selectBody a source residual)

def partBody {V : List Kind} (source left right : Expr V ctx) :
    Form sig (.partition :: V) :=
  let w : Expr (.partition :: V) .partition := .var (.head (V := V) .partition)
  .conj (.eq (partitionSourceAt w) (Term.rename (Ren.weaken .partition) source))
    (.conj (.eq (partitionLeftAt w) (Term.rename (Ren.weaken .partition) left))
      (.eq (partitionRightAt w) (Term.rename (Ren.weaken .partition) right)))

/-- Every source position is routed to exactly one of the two ordered
outputs. -/
def part {V : List Kind} (source left right : Expr V ctx) : Form sig V :=
  .ex .partition (partBody source left right)

private def hereFields {V : List Kind} (a : Expr V item) (residual : Expr V ctx) :
    (field : Fin (grammar.grammar.fields
      ({ val := .selectHere, property := rfl } : grammar.ConstructorAt .selection)).length) ->
      Term sig V (grammar.grammar.fields
        ({ val := .selectHere, property := rfl } : grammar.ConstructorAt .selection))[field] :=
  fun | Fin.mk 0 _ => a | Fin.mk 1 _ => residual

private def noParameters {V : List Kind} :
    (parameter : Fin 0) -> Term sig V ([] : List Kind)[parameter] := fun index =>
  nomatch index

private abbrev selectionHereConstructor :
    grammar.ConstructorAt selectionSourceDefinition.recursiveSort :=
  { val := .selectHere, property := rfl }

private abbrev selectionThereConstructor :
    grammar.ConstructorAt selectionSourceDefinition.recursiveSort :=
  { val := .selectThere, property := rfl }

private abbrev partitionEmptyConstructor :
    grammar.ConstructorAt partitionSourceDefinition.recursiveSort :=
  { val := .partEmpty, property := rfl }

private abbrev partitionLeftConstructor :
    grammar.ConstructorAt partitionSourceDefinition.recursiveSort :=
  { val := .partLeft, property := rfl }

private abbrev partitionRightConstructor :
    grammar.ConstructorAt partitionSourceDefinition.recursiveSort :=
  { val := .partRight, property := rfl }

private theorem selectionSourceInstance {mode : RMode} {V : List Kind}
    {H : List (Form sig V)}
    (constructor : grammar.ConstructorAt selectionSourceDefinition.recursiveSort)
    (fields : (index : Fin
      (grammar.grammar.fields constructor).length) ->
      Term sig V (grammar.grammar.fields constructor)[index])
    (parameters : (parameter : Fin
      selectionSourceDefinition.plan.parameterSorts.length) ->
      Term sig V selectionSourceDefinition.plan.parameterSorts[parameter]) :
    JointDerives evidenceFamily mode H
      (selectionSourceDefinition.equationInstance
        constructor fields parameters) := by
  have raw := JointDerives.equationInstance (family := evidenceFamily)
    (mode := mode) (H := H) (V := V) selectionSourceIndex
    constructor fields parameters
  change JointDerives evidenceFamily mode H
    ((evidenceFamilyDefinition selectionSourceIndex).equationInstance
      constructor fields parameters) at raw
  unfold evidenceFamilyDefinition at raw
  exact raw

private theorem selectionSelectedInstance {mode : RMode} {V : List Kind}
    {H : List (Form sig V)}
    (constructor : grammar.ConstructorAt selectionSelectedDefinition.recursiveSort)
    (fields : (index : Fin
      (grammar.grammar.fields constructor).length) ->
      Term sig V (grammar.grammar.fields constructor)[index])
    (parameters : (parameter : Fin
      selectionSelectedDefinition.plan.parameterSorts.length) ->
      Term sig V selectionSelectedDefinition.plan.parameterSorts[parameter]) :
    JointDerives evidenceFamily mode H
      (selectionSelectedDefinition.equationInstance
        constructor fields parameters) := by
  have raw := JointDerives.equationInstance (family := evidenceFamily)
    (mode := mode) (H := H) (V := V) selectionSelectedIndex
    constructor fields parameters
  change JointDerives evidenceFamily mode H
    ((evidenceFamilyDefinition selectionSelectedIndex).equationInstance
      constructor fields parameters) at raw
  unfold evidenceFamilyDefinition at raw
  exact raw

private theorem selectionResidualInstance {mode : RMode} {V : List Kind}
    {H : List (Form sig V)}
    (constructor : grammar.ConstructorAt selectionResidualDefinition.recursiveSort)
    (fields : (index : Fin
      (grammar.grammar.fields constructor).length) ->
      Term sig V (grammar.grammar.fields constructor)[index])
    (parameters : (parameter : Fin
      selectionResidualDefinition.plan.parameterSorts.length) ->
      Term sig V selectionResidualDefinition.plan.parameterSorts[parameter]) :
    JointDerives evidenceFamily mode H
      (selectionResidualDefinition.equationInstance
        constructor fields parameters) := by
  have raw := JointDerives.equationInstance (family := evidenceFamily)
    (mode := mode) (H := H) (V := V) selectionResidualIndex
    constructor fields parameters
  change JointDerives evidenceFamily mode H
    ((evidenceFamilyDefinition selectionResidualIndex).equationInstance
      constructor fields parameters) at raw
  unfold evidenceFamilyDefinition at raw
  exact raw

private theorem partitionSourceInstance {mode : RMode} {V : List Kind}
    {H : List (Form sig V)}
    (constructor : grammar.ConstructorAt partitionSourceDefinition.recursiveSort)
    (fields : (index : Fin
      (grammar.grammar.fields constructor).length) ->
      Term sig V (grammar.grammar.fields constructor)[index])
    (parameters : (parameter : Fin
      partitionSourceDefinition.plan.parameterSorts.length) ->
      Term sig V partitionSourceDefinition.plan.parameterSorts[parameter]) :
    JointDerives evidenceFamily mode H
      (partitionSourceDefinition.equationInstance
        constructor fields parameters) := by
  have raw := JointDerives.equationInstance (family := evidenceFamily)
    (mode := mode) (H := H) (V := V) partitionSourceIndex
    constructor fields parameters
  change JointDerives evidenceFamily mode H
    ((evidenceFamilyDefinition partitionSourceIndex).equationInstance
      constructor fields parameters) at raw
  unfold evidenceFamilyDefinition at raw
  exact raw

private theorem partitionLeftInstance {mode : RMode} {V : List Kind}
    {H : List (Form sig V)}
    (constructor : grammar.ConstructorAt partitionLeftDefinition.recursiveSort)
    (fields : (index : Fin
      (grammar.grammar.fields constructor).length) ->
      Term sig V (grammar.grammar.fields constructor)[index])
    (parameters : (parameter : Fin
      partitionLeftDefinition.plan.parameterSorts.length) ->
      Term sig V partitionLeftDefinition.plan.parameterSorts[parameter]) :
    JointDerives evidenceFamily mode H
      (partitionLeftDefinition.equationInstance
        constructor fields parameters) := by
  have raw := JointDerives.equationInstance (family := evidenceFamily)
    (mode := mode) (H := H) (V := V) partitionLeftIndex
    constructor fields parameters
  change JointDerives evidenceFamily mode H
    ((evidenceFamilyDefinition partitionLeftIndex).equationInstance
      constructor fields parameters) at raw
  unfold evidenceFamilyDefinition at raw
  exact raw

private theorem partitionRightInstance {mode : RMode} {V : List Kind}
    {H : List (Form sig V)}
    (constructor : grammar.ConstructorAt partitionRightDefinition.recursiveSort)
    (fields : (index : Fin
      (grammar.grammar.fields constructor).length) ->
      Term sig V (grammar.grammar.fields constructor)[index])
    (parameters : (parameter : Fin
      partitionRightDefinition.plan.parameterSorts.length) ->
      Term sig V partitionRightDefinition.plan.parameterSorts[parameter]) :
    JointDerives evidenceFamily mode H
      (partitionRightDefinition.equationInstance
        constructor fields parameters) := by
  have raw := JointDerives.equationInstance (family := evidenceFamily)
    (mode := mode) (H := H) (V := V) partitionRightIndex
    constructor fields parameters
  change JointDerives evidenceFamily mode H
    ((evidenceFamilyDefinition partitionRightIndex).equationInstance
      constructor fields parameters) at raw
  unfold evidenceFamilyDefinition at raw
  exact raw

private theorem instanceSub_inPrefix
    {definition : FunctionDefinition grammar}
    (constructor : grammar.ConstructorAt definition.recursiveSort) {V : List Kind}
    (fields : (index : Fin (grammar.grammar.fields constructor).length) ->
      Term sig V (grammar.grammar.fields constructor)[index])
    (parameters : (parameter : Fin
      definition.plan.parameterSorts.length) ->
      Term sig V definition.plan.parameterSorts[parameter])
    (index : Fin (grammar.grammar.fields constructor).length) :
    Term.subst (definition.instanceSub constructor fields parameters)
      (.var (Var.inPrefix (V := definition.plan.parameterSorts)
        (grammar.grammar.fields constructor) index)) = fields index := by
  unfold FunctionDefinition.instanceSub Term.subst
  exact Sub.ofScope_appendTerms_inPrefix
    (grammar.grammar.fields constructor)
    definition.plan.parameterSorts fields parameters index

private theorem subst_equationLeft
    {definition : FunctionDefinition grammar}
    (constructor : grammar.ConstructorAt definition.recursiveSort) {W : List Kind}
    (sigma : Sub sig (definition.fieldScope constructor) W)
    (recursive : Term sig W definition.recursiveSort)
    (recursiveEq : Term.subst sigma
      (definition.recursiveArgumentTerm constructor) = recursive) :
    Term.subst sigma (definition.equationLeft constructor) =
      definition.plan.callTerm recursive
        (fun parameter => Term.subst sigma
          (definition.parameterTerm constructor parameter)) := by
  unfold FunctionDefinition.equationLeft
  rw [ArgumentPlan.callTerm_subst, recursiveEq]

private theorem subst_selectionSource {V W : List Kind} (sigma : Sub sig V W)
    (selection : Expr V .selection) :
    Term.subst sigma (selectionSourceAt selection) =
      selectionSourceAt (Term.subst sigma selection) := by
  unfold selectionSourceAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_selectionSelected {V W : List Kind} (sigma : Sub sig V W)
    (selection : Expr V .selection) :
    Term.subst sigma (selectionSelectedAt selection) =
      selectionSelectedAt (Term.subst sigma selection) := by
  unfold selectionSelectedAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_selectionResidual {V W : List Kind} (sigma : Sub sig V W)
    (selection : Expr V .selection) :
    Term.subst sigma (selectionResidualAt selection) =
      selectionResidualAt (Term.subst sigma selection) := by
  unfold selectionResidualAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_partitionSource {V W : List Kind} (sigma : Sub sig V W)
    (partition : Expr V .partition) :
    Term.subst sigma (partitionSourceAt partition) =
      partitionSourceAt (Term.subst sigma partition) := by
  unfold partitionSourceAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_partitionLeft {V W : List Kind} (sigma : Sub sig V W)
    (partition : Expr V .partition) :
    Term.subst sigma (partitionLeftAt partition) =
      partitionLeftAt (Term.subst sigma partition) := by
  unfold partitionLeftAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_partitionRight {V W : List Kind} (sigma : Sub sig V W)
    (partition : Expr V .partition) :
    Term.subst sigma (partitionRightAt partition) =
      partitionRightAt (Term.subst sigma partition) := by
  unfold partitionRightAt
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_callSelectionSource {V W : List Kind}
    (sigma : Sub sig V W) (selection : Expr V .selection) :
    Term.subst sigma (callSelectionSource selection) =
      callSelectionSource (Term.subst sigma selection) := by
  unfold callSelectionSource
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_callSelectionSelected {V W : List Kind}
    (sigma : Sub sig V W) (selection : Expr V .selection) :
    Term.subst sigma (callSelectionSelected selection) =
      callSelectionSelected (Term.subst sigma selection) := by
  unfold callSelectionSelected
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_callSelectionResidual {V W : List Kind}
    (sigma : Sub sig V W) (selection : Expr V .selection) :
    Term.subst sigma (callSelectionResidual selection) =
      callSelectionResidual (Term.subst sigma selection) := by
  unfold callSelectionResidual
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_callPartitionSource {V W : List Kind}
    (sigma : Sub sig V W) (partition : Expr V .partition) :
    Term.subst sigma (callPartitionSource partition) =
      callPartitionSource (Term.subst sigma partition) := by
  unfold callPartitionSource
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_callPartitionLeft {V W : List Kind}
    (sigma : Sub sig V W) (partition : Expr V .partition) :
    Term.subst sigma (callPartitionLeft partition) =
      callPartitionLeft (Term.subst sigma partition) := by
  unfold callPartitionLeft
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_callPartitionRight {V W : List Kind}
    (sigma : Sub sig V W) (partition : Expr V .partition) :
    Term.subst sigma (callPartitionRight partition) =
      callPartitionRight (Term.subst sigma partition) := by
  unfold callPartitionRight
  rw [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl

private theorem subst_nilExpr {V W : List Kind} (sigma : Sub sig V W) :
    Term.subst sigma (nil (V := V)) = nil (V := W) := by
  unfold nil
  rw [Term.subst]
  congr 1
  funext index
  exact Fin.elim0 index

private theorem selectionSourcePlan_call {V : List Kind}
    (selection : Expr V .selection) :
    selectionSourcePlan.callTerm selection (fun parameter => nomatch parameter) =
      selectionSourceAt selection := by
  unfold selectionSourcePlan selectionSourceAt ArgumentPlan.callTerm
    ArgumentPlan.callArgument
  simp
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => simp

private theorem selectionSelectedPlan_call {V : List Kind}
    (selection : Expr V .selection) :
    selectionSelectedPlan.callTerm selection (fun parameter => nomatch parameter) =
      selectionSelectedAt selection := by
  unfold selectionSelectedPlan selectionSelectedAt ArgumentPlan.callTerm
    ArgumentPlan.callArgument
  simp
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => simp

private theorem selectionResidualPlan_call {V : List Kind}
    (selection : Expr V .selection) :
    selectionResidualPlan.callTerm selection (fun parameter => nomatch parameter) =
      selectionResidualAt selection := by
  unfold selectionResidualPlan selectionResidualAt ArgumentPlan.callTerm
    ArgumentPlan.callArgument
  simp
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => simp

private theorem partitionSourcePlan_call {V : List Kind}
    (partition : Expr V .partition) :
    partitionSourcePlan.callTerm partition (fun parameter => nomatch parameter) =
      partitionSourceAt partition := by
  unfold partitionSourcePlan partitionSourceAt ArgumentPlan.callTerm
    ArgumentPlan.callArgument
  simp
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => simp

private theorem partitionLeftPlan_call {V : List Kind}
    (partition : Expr V .partition) :
    partitionLeftPlan.callTerm partition (fun parameter => nomatch parameter) =
      partitionLeftAt partition := by
  unfold partitionLeftPlan partitionLeftAt ArgumentPlan.callTerm
    ArgumentPlan.callArgument
  simp
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => simp

private theorem partitionRightPlan_call {V : List Kind}
    (partition : Expr V .partition) :
    partitionRightPlan.callTerm partition (fun parameter => nomatch parameter) =
      partitionRightAt partition := by
  unfold partitionRightPlan partitionRightAt ArgumentPlan.callTerm
    ArgumentPlan.callArgument
  simp
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => simp

theorem selectionSourceClause {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (constructor : grammar.ConstructorAt .selection) :
    JointDerives evidenceFamily mode H
      (selectionSourceDefinition.equationFormulaAt V constructor) := by
  have raw := JointDerives.equation (family := evidenceFamily) (mode := mode)
    (V := V) (H := H) selectionSourceIndex constructor
  change JointDerives evidenceFamily mode H
    ((evidenceFamilyDefinition selectionSourceIndex).equationFormulaAt V
      constructor) at raw
  unfold evidenceFamilyDefinition at raw
  exact raw

theorem selectionHereSource_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (a : Expr V item) (residual : Expr V ctx) :
    JointDerives evidenceFamily mode H
      (.eq (selectionSourceAt (selectHereTerm a residual)) (cons a residual)) := by
  let fields : (field : Fin
      (grammar.grammar.fields selectionHereConstructor).length) ->
      Term sig V
        (grammar.grammar.fields selectionHereConstructor)[field] :=
    hereFields a residual
  let parameters : (parameter : Fin
      selectionSourceDefinition.plan.parameterSorts.length) ->
      Term sig V selectionSourceDefinition.plan.parameterSorts[parameter] :=
    noParameters (V := V)
  let sigma := selectionSourceDefinition.instanceSub
    selectionHereConstructor fields parameters
  have raw := JointDerives.equationInstance (family := evidenceFamily)
    (mode := mode) (H := H) (V := V) selectionSourceIndex
    selectionHereConstructor fields parameters
  change JointDerives evidenceFamily mode H
    ((evidenceFamilyDefinition selectionSourceIndex).equationInstance
      selectionHereConstructor fields parameters) at raw
  unfold evidenceFamilyDefinition at raw
  change JointDerives evidenceFamily mode H
    (selectionSourceDefinition.equationInstance
      selectionHereConstructor fields parameters) at raw
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (selectionSourceDefinition.equationLeft selectionHereConstructor))
      (Term.subst sigma
        (selectionSourceDefinition.equation selectionHereConstructor).right)) at raw
  have recursiveTerm : Term.subst sigma
      (selectionSourceDefinition.recursiveArgumentTerm
        selectionHereConstructor) =
      selectHereTerm a residual := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm selectHereTerm
    simp only [Term.subst]
    congr 1
    funext field
    change Sub.ofScope
      (grammar.grammar.fields selectionHereConstructor ++ [])
      (Sub.appendTerms (grammar.grammar.fields selectionHereConstructor) []
        fields parameters)
      (grammar.grammar.fields selectionHereConstructor)[field]
      (Var.inPrefix (V := [])
        (grammar.grammar.fields selectionHereConstructor) field) = _
    rw [Sub.ofScope_appendTerms_inPrefix]
    match field with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ => rfl
  have leftTerm : Term.subst sigma
      (selectionSourceDefinition.equationLeft selectionHereConstructor) =
      selectionSourceAt (selectHereTerm a residual) := by
    unfold FunctionDefinition.equationLeft
    rw [ArgumentPlan.callTerm_subst]
    change selectionSourcePlan.callTerm
      (Term.subst sigma
        (selectionSourceDefinition.recursiveArgumentTerm
          selectionHereConstructor))
      (fun parameter => Term.subst sigma
        (selectionSourceDefinition.parameterTerm
          selectionHereConstructor parameter)) = _
    rw [recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (selectionSourceDefinition.parameterTerm
            selectionHereConstructor parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    unfold selectionSourcePlan selectionSourceAt ArgumentPlan.callTerm
      ArgumentPlan.callArgument
    simp
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ => simp
  have rightTerm : Term.subst sigma
      (selectionSourceDefinition.equation selectionHereConstructor).right =
      cons a residual := by
    have rhsHere : selectionSourceRhs selectionHereConstructor =
        cons (field [item, ctx] 0) (field [item, ctx] 1) := rfl
    change Term.subst sigma
      (selectionSourceRhs selectionHereConstructor) = cons a residual
    rw [rhsHere]
    simp only [sigma, FunctionDefinition.instanceSub, selectionSourceDefinition,
      selectionSourceRhs, selectionHereConstructor, cons, Term.subst]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ =>
        dsimp only
        change Sub.ofScope
          (grammar.grammar.fields selectionHereConstructor ++ [])
          (Sub.appendTerms (grammar.grammar.fields selectionHereConstructor) []
            fields parameters)
          item (Var.inPrefix (V := [])
            (grammar.grammar.fields selectionHereConstructor) 0) = a
        have fieldValue := Sub.ofScope_appendTerms_inPrefix
          (grammar.grammar.fields selectionHereConstructor) []
          fields parameters
          (0 : Fin (grammar.grammar.fields selectionHereConstructor).length)
        have indexZero :
            (0 : Fin (grammar.grammar.fields selectionHereConstructor).length) =
              (Fin.mk 0 (by decide) : Fin
                (grammar.grammar.fields selectionHereConstructor).length) := rfl
        rw [indexZero] at fieldValue
        dsimp only [fields, hereFields] at fieldValue
        exact fieldValue
    | Fin.mk 1 _ =>
        dsimp only
        change Sub.ofScope
          (grammar.grammar.fields selectionHereConstructor ++ [])
          (Sub.appendTerms (grammar.grammar.fields selectionHereConstructor) []
            fields parameters)
          ctx (Var.inPrefix (V := [])
            (grammar.grammar.fields selectionHereConstructor) 1) =
            residual
        have fieldValue := Sub.ofScope_appendTerms_inPrefix
          (grammar.grammar.fields selectionHereConstructor) []
          fields parameters
          (1 : Fin (grammar.grammar.fields selectionHereConstructor).length)
        have indexOne :
            (1 : Fin (grammar.grammar.fields selectionHereConstructor).length) =
              (Fin.mk 1 (by decide) : Fin
                (grammar.grammar.fields selectionHereConstructor).length) := rfl
        rw [indexOne] at fieldValue
        dsimp only [fields, hereFields] at fieldValue
        exact fieldValue
  rw [leftTerm, rightTerm] at raw
  exact raw

theorem selectionHereSelected_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (a : Expr V item) (residual : Expr V ctx) :
    JointDerives evidenceFamily mode H
      (.eq (selectionSelectedAt (selectHereTerm a residual)) a) := by
  let fields : (field : Fin
      (grammar.grammar.fields selectionHereConstructor).length) ->
      Term sig V
        (grammar.grammar.fields selectionHereConstructor)[field] :=
    hereFields a residual
  let parameters : (parameter : Fin
      selectionSelectedDefinition.plan.parameterSorts.length) ->
      Term sig V selectionSelectedDefinition.plan.parameterSorts[parameter] :=
    noParameters (V := V)
  let sigma := selectionSelectedDefinition.instanceSub
    selectionHereConstructor fields parameters
  have raw := selectionSelectedInstance (mode := mode) (H := H) (V := V)
    selectionHereConstructor fields parameters
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (selectionSelectedDefinition.equationLeft selectionHereConstructor))
      (Term.subst sigma
        (selectionSelectedDefinition.equation selectionHereConstructor).right)) at raw
  have recursiveTerm : Term.subst sigma
      (selectionSelectedDefinition.recursiveArgumentTerm
        selectionHereConstructor) = selectHereTerm a residual := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm selectHereTerm
    simp only [Term.subst]
    congr 1
    funext field
    change Sub.ofScope
      (grammar.grammar.fields selectionHereConstructor ++ [])
      (Sub.appendTerms (grammar.grammar.fields selectionHereConstructor) []
        fields parameters)
      (grammar.grammar.fields selectionHereConstructor)[field]
      (Var.inPrefix (V := [])
        (grammar.grammar.fields selectionHereConstructor) field) = _
    rw [Sub.ofScope_appendTerms_inPrefix]
    match field with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ => rfl
  have leftTerm : Term.subst sigma
      (selectionSelectedDefinition.equationLeft selectionHereConstructor) =
      selectionSelectedAt (selectHereTerm a residual) := by
    rw [subst_equationLeft (definition := selectionSelectedDefinition)
      selectionHereConstructor sigma (selectHereTerm a residual) recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (selectionSelectedDefinition.parameterTerm
            selectionHereConstructor parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    exact selectionSelectedPlan_call (selectHereTerm a residual)
  have rightTerm : Term.subst sigma
      (selectionSelectedDefinition.equation selectionHereConstructor).right = a := by
    have rhsHere : selectionSelectedRhs selectionHereConstructor =
        field [item, ctx] 0 := rfl
    change Term.subst sigma
      (selectionSelectedRhs selectionHereConstructor) = a
    rw [rhsHere]
    change Term.subst sigma
      (.var (Var.inPrefix (V := ([] : List Kind)) [item, ctx] 0)) = a
    have fieldValue := instanceSub_inPrefix
      (definition := selectionSelectedDefinition)
      selectionHereConstructor fields parameters
      (0 : Fin (grammar.grammar.fields selectionHereConstructor).length)
    have indexZero :
        (0 : Fin (grammar.grammar.fields selectionHereConstructor).length) =
          (Fin.mk 0 (by decide) : Fin
            (grammar.grammar.fields selectionHereConstructor).length) := rfl
    rw [indexZero] at fieldValue
    dsimp only [fields, hereFields] at fieldValue
    simpa [sigma] using fieldValue
  rw [leftTerm, rightTerm] at raw
  exact raw

theorem selectionHereResidual_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (a : Expr V item) (residual : Expr V ctx) :
    JointDerives evidenceFamily mode H
      (.eq (selectionResidualAt (selectHereTerm a residual)) residual) := by
  let fields : (field : Fin
      (grammar.grammar.fields selectionHereConstructor).length) ->
      Term sig V
        (grammar.grammar.fields selectionHereConstructor)[field] :=
    hereFields a residual
  let parameters : (parameter : Fin
      selectionResidualDefinition.plan.parameterSorts.length) ->
      Term sig V selectionResidualDefinition.plan.parameterSorts[parameter] :=
    noParameters (V := V)
  let sigma := selectionResidualDefinition.instanceSub
    selectionHereConstructor fields parameters
  have raw := selectionResidualInstance (mode := mode) (H := H) (V := V)
    selectionHereConstructor fields parameters
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (selectionResidualDefinition.equationLeft selectionHereConstructor))
      (Term.subst sigma
        (selectionResidualDefinition.equation selectionHereConstructor).right)) at raw
  have recursiveTerm : Term.subst sigma
      (selectionResidualDefinition.recursiveArgumentTerm
        selectionHereConstructor) = selectHereTerm a residual := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm selectHereTerm
    simp only [Term.subst]
    congr 1
    funext field
    change Sub.ofScope
      (grammar.grammar.fields selectionHereConstructor ++ [])
      (Sub.appendTerms (grammar.grammar.fields selectionHereConstructor) []
        fields parameters)
      (grammar.grammar.fields selectionHereConstructor)[field]
      (Var.inPrefix (V := [])
        (grammar.grammar.fields selectionHereConstructor) field) = _
    rw [Sub.ofScope_appendTerms_inPrefix]
    match field with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ => rfl
  have leftTerm : Term.subst sigma
      (selectionResidualDefinition.equationLeft selectionHereConstructor) =
      selectionResidualAt (selectHereTerm a residual) := by
    rw [subst_equationLeft (definition := selectionResidualDefinition)
      selectionHereConstructor sigma (selectHereTerm a residual) recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (selectionResidualDefinition.parameterTerm
            selectionHereConstructor parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    exact selectionResidualPlan_call (selectHereTerm a residual)
  have rightTerm : Term.subst sigma
      (selectionResidualDefinition.equation selectionHereConstructor).right =
      residual := by
    have rhsHere : selectionResidualRhs selectionHereConstructor =
        field [item, ctx] 1 := rfl
    change Term.subst sigma
      (selectionResidualRhs selectionHereConstructor) = residual
    rw [rhsHere]
    change Term.subst sigma
      (.var (Var.inPrefix (V := ([] : List Kind)) [item, ctx] 1)) =
        residual
    have fieldValue := instanceSub_inPrefix
      (definition := selectionResidualDefinition)
      selectionHereConstructor fields parameters
      (1 : Fin (grammar.grammar.fields selectionHereConstructor).length)
    have indexOne :
        (1 : Fin (grammar.grammar.fields selectionHereConstructor).length) =
          (Fin.mk 1 (by decide) : Fin
            (grammar.grammar.fields selectionHereConstructor).length) := rfl
    rw [indexOne] at fieldValue
    dsimp only [fields, hereFields] at fieldValue
    simpa [sigma] using fieldValue
  rw [leftTerm, rightTerm] at raw
  exact raw

private def selectionThereFields {V : List Kind}
    (head : Expr V item) (rest : Expr V .selection) :
    (field : Fin
      (grammar.grammar.fields selectionThereConstructor).length) ->
      Term sig V
        (grammar.grammar.fields selectionThereConstructor)[field] :=
  fun | Fin.mk 0 _ => head | Fin.mk 1 _ => rest

theorem selectionThereSource_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (rest : Expr V .selection) :
    JointDerives evidenceFamily mode H
      (.eq (selectionSourceAt (selectThereTerm head rest))
        (cons head (selectionSourceAt rest))) := by
  let fields := selectionThereFields head rest
  let parameters : (parameter : Fin
      selectionSourceDefinition.plan.parameterSorts.length) ->
      Term sig V selectionSourceDefinition.plan.parameterSorts[parameter] :=
    noParameters (V := V)
  let sigma := selectionSourceDefinition.instanceSub
    selectionThereConstructor fields parameters
  have raw := selectionSourceInstance (mode := mode) (H := H) (V := V)
    selectionThereConstructor fields parameters
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (selectionSourceDefinition.equationLeft selectionThereConstructor))
      (Term.subst sigma
        (selectionSourceDefinition.equation selectionThereConstructor).right)) at raw
  have recursiveTerm : Term.subst sigma
      (selectionSourceDefinition.recursiveArgumentTerm
        selectionThereConstructor) = selectThereTerm head rest := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm selectThereTerm
    simp only [Term.subst]
    congr 1
    funext field
    change Sub.ofScope
      (grammar.grammar.fields selectionThereConstructor ++ [])
      (Sub.appendTerms (grammar.grammar.fields selectionThereConstructor) []
        fields parameters)
      (grammar.grammar.fields selectionThereConstructor)[field]
      (Var.inPrefix (V := [])
        (grammar.grammar.fields selectionThereConstructor) field) = _
    rw [Sub.ofScope_appendTerms_inPrefix]
    match field with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ => rfl
  have leftTerm : Term.subst sigma
      (selectionSourceDefinition.equationLeft selectionThereConstructor) =
      selectionSourceAt (selectThereTerm head rest) := by
    rw [subst_equationLeft (definition := selectionSourceDefinition)
      selectionThereConstructor sigma (selectThereTerm head rest) recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (selectionSourceDefinition.parameterTerm
            selectionThereConstructor parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    exact selectionSourcePlan_call (selectThereTerm head rest)
  have rightTerm : Term.subst sigma
      (selectionSourceDefinition.equation selectionThereConstructor).right =
      cons head (selectionSourceAt rest) := by
    have rhsThere : selectionSourceRhs selectionThereConstructor =
        cons (field [item, .selection] 0)
          (callSelectionSource (field [item, .selection] 1)) := rfl
    change Term.subst sigma
      (selectionSourceRhs selectionThereConstructor) = _
    rw [rhsThere]
    rw [subst_cons, subst_callSelectionSource]
    congr 1
  rw [leftTerm, rightTerm] at raw
  exact raw

theorem selectionThereSelected_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (rest : Expr V .selection) :
    JointDerives evidenceFamily mode H
      (.eq (selectionSelectedAt (selectThereTerm head rest))
        (selectionSelectedAt rest)) := by
  let fields := selectionThereFields head rest
  let parameters : (parameter : Fin
      selectionSelectedDefinition.plan.parameterSorts.length) ->
      Term sig V selectionSelectedDefinition.plan.parameterSorts[parameter] :=
    noParameters (V := V)
  let sigma := selectionSelectedDefinition.instanceSub
    selectionThereConstructor fields parameters
  have raw := selectionSelectedInstance (mode := mode) (H := H) (V := V)
    selectionThereConstructor fields parameters
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (selectionSelectedDefinition.equationLeft selectionThereConstructor))
      (Term.subst sigma
        (selectionSelectedDefinition.equation selectionThereConstructor).right)) at raw
  have recursiveTerm : Term.subst sigma
      (selectionSelectedDefinition.recursiveArgumentTerm
        selectionThereConstructor) = selectThereTerm head rest := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm selectThereTerm
    simp only [Term.subst]
    congr 1
    funext field
    change Sub.ofScope
      (grammar.grammar.fields selectionThereConstructor ++ [])
      (Sub.appendTerms (grammar.grammar.fields selectionThereConstructor) []
        fields parameters)
      (grammar.grammar.fields selectionThereConstructor)[field]
      (Var.inPrefix (V := [])
        (grammar.grammar.fields selectionThereConstructor) field) = _
    rw [Sub.ofScope_appendTerms_inPrefix]
    match field with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ => rfl
  have leftTerm : Term.subst sigma
      (selectionSelectedDefinition.equationLeft selectionThereConstructor) =
      selectionSelectedAt (selectThereTerm head rest) := by
    rw [subst_equationLeft (definition := selectionSelectedDefinition)
      selectionThereConstructor sigma (selectThereTerm head rest) recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (selectionSelectedDefinition.parameterTerm
            selectionThereConstructor parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    exact selectionSelectedPlan_call (selectThereTerm head rest)
  have rightTerm : Term.subst sigma
      (selectionSelectedDefinition.equation selectionThereConstructor).right =
      selectionSelectedAt rest := by
    have rhsThere : selectionSelectedRhs selectionThereConstructor =
        callSelectionSelected (field [item, .selection] 1) := rfl
    change Term.subst sigma
      (selectionSelectedRhs selectionThereConstructor) = _
    rw [rhsThere, subst_callSelectionSelected]
    rfl
  rw [leftTerm, rightTerm] at raw
  exact raw

theorem selectionThereResidual_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (rest : Expr V .selection) :
    JointDerives evidenceFamily mode H
      (.eq (selectionResidualAt (selectThereTerm head rest))
        (cons head (selectionResidualAt rest))) := by
  let fields := selectionThereFields head rest
  let parameters : (parameter : Fin
      selectionResidualDefinition.plan.parameterSorts.length) ->
      Term sig V selectionResidualDefinition.plan.parameterSorts[parameter] :=
    noParameters (V := V)
  let sigma := selectionResidualDefinition.instanceSub
    selectionThereConstructor fields parameters
  have raw := selectionResidualInstance (mode := mode) (H := H) (V := V)
    selectionThereConstructor fields parameters
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (selectionResidualDefinition.equationLeft selectionThereConstructor))
      (Term.subst sigma
        (selectionResidualDefinition.equation selectionThereConstructor).right)) at raw
  have recursiveTerm : Term.subst sigma
      (selectionResidualDefinition.recursiveArgumentTerm
        selectionThereConstructor) = selectThereTerm head rest := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm selectThereTerm
    simp only [Term.subst]
    congr 1
    funext field
    change Sub.ofScope
      (grammar.grammar.fields selectionThereConstructor ++ [])
      (Sub.appendTerms (grammar.grammar.fields selectionThereConstructor) []
        fields parameters)
      (grammar.grammar.fields selectionThereConstructor)[field]
      (Var.inPrefix (V := [])
        (grammar.grammar.fields selectionThereConstructor) field) = _
    rw [Sub.ofScope_appendTerms_inPrefix]
    match field with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ => rfl
  have leftTerm : Term.subst sigma
      (selectionResidualDefinition.equationLeft selectionThereConstructor) =
      selectionResidualAt (selectThereTerm head rest) := by
    rw [subst_equationLeft (definition := selectionResidualDefinition)
      selectionThereConstructor sigma (selectThereTerm head rest) recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (selectionResidualDefinition.parameterTerm
            selectionThereConstructor parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    exact selectionResidualPlan_call (selectThereTerm head rest)
  have rightTerm : Term.subst sigma
      (selectionResidualDefinition.equation selectionThereConstructor).right =
      cons head (selectionResidualAt rest) := by
    have rhsThere : selectionResidualRhs selectionThereConstructor =
        cons (field [item, .selection] 0)
          (callSelectionResidual (field [item, .selection] 1)) := rfl
    change Term.subst sigma
      (selectionResidualRhs selectionThereConstructor) = _
    rw [rhsThere, subst_cons, subst_callSelectionResidual]
    congr 1
  rw [leftTerm, rightTerm] at raw
  exact raw

private def partitionLeftFields {V : List Kind}
    (head : Expr V item) (rest : Expr V .partition) :
    (field : Fin
      (grammar.grammar.fields partitionLeftConstructor).length) ->
      Term sig V
        (grammar.grammar.fields partitionLeftConstructor)[field] :=
  fun | Fin.mk 0 _ => head | Fin.mk 1 _ => rest

private def partitionRightFields {V : List Kind}
    (head : Expr V item) (rest : Expr V .partition) :
    (field : Fin
      (grammar.grammar.fields partitionRightConstructor).length) ->
      Term sig V
        (grammar.grammar.fields partitionRightConstructor)[field] :=
  fun | Fin.mk 0 _ => head | Fin.mk 1 _ => rest

theorem partitionEmptySource_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} :
    JointDerives evidenceFamily mode H
      (.eq (partitionSourceAt (partEmptyTerm (V := V))) (nil (V := V))) := by
  let fields : (field : Fin
      (grammar.grammar.fields partitionEmptyConstructor).length) ->
      Term sig V
        (grammar.grammar.fields partitionEmptyConstructor)[field] :=
    fun index => nomatch index
  let parameters : (parameter : Fin
      partitionSourceDefinition.plan.parameterSorts.length) ->
      Term sig V partitionSourceDefinition.plan.parameterSorts[parameter] :=
    noParameters (V := V)
  let sigma := partitionSourceDefinition.instanceSub
    partitionEmptyConstructor fields parameters
  have raw := partitionSourceInstance (mode := mode) (H := H) (V := V)
    partitionEmptyConstructor fields parameters
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (partitionSourceDefinition.equationLeft partitionEmptyConstructor))
      (Term.subst sigma
        (partitionSourceDefinition.equation partitionEmptyConstructor).right)) at raw
  have recursiveTerm : Term.subst sigma
      (partitionSourceDefinition.recursiveArgumentTerm
        partitionEmptyConstructor) = partEmptyTerm (V := V) := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm partEmptyTerm
    simp only [Term.subst]
    congr 1
    funext index
    exact Fin.elim0 index
  have leftTerm : Term.subst sigma
      (partitionSourceDefinition.equationLeft partitionEmptyConstructor) =
      partitionSourceAt (partEmptyTerm (V := V)) := by
    rw [subst_equationLeft (definition := partitionSourceDefinition)
      partitionEmptyConstructor sigma (partEmptyTerm (V := V)) recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (partitionSourceDefinition.parameterTerm
            partitionEmptyConstructor parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    exact partitionSourcePlan_call (partEmptyTerm (V := V))
  have rightTerm : Term.subst sigma
      (partitionSourceDefinition.equation partitionEmptyConstructor).right =
      nil (V := V) := by
    change Term.subst sigma (partitionSourceRhs partitionEmptyConstructor) =
      nil (V := V)
    dsimp only [partitionSourceRhs, partitionEmptyConstructor]
    exact subst_nilExpr sigma
  rw [leftTerm, rightTerm] at raw
  exact raw

theorem partitionEmptyLeft_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} :
    JointDerives evidenceFamily mode H
      (.eq (partitionLeftAt (partEmptyTerm (V := V))) (nil (V := V))) := by
  let fields : (field : Fin
      (grammar.grammar.fields partitionEmptyConstructor).length) ->
      Term sig V
        (grammar.grammar.fields partitionEmptyConstructor)[field] :=
    fun index => nomatch index
  let parameters : (parameter : Fin
      partitionLeftDefinition.plan.parameterSorts.length) ->
      Term sig V partitionLeftDefinition.plan.parameterSorts[parameter] :=
    noParameters (V := V)
  let sigma := partitionLeftDefinition.instanceSub
    partitionEmptyConstructor fields parameters
  have raw := partitionLeftInstance (mode := mode) (H := H) (V := V)
    partitionEmptyConstructor fields parameters
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (partitionLeftDefinition.equationLeft partitionEmptyConstructor))
      (Term.subst sigma
        (partitionLeftDefinition.equation partitionEmptyConstructor).right)) at raw
  have recursiveTerm : Term.subst sigma
      (partitionLeftDefinition.recursiveArgumentTerm
        partitionEmptyConstructor) = partEmptyTerm (V := V) := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm partEmptyTerm
    simp only [Term.subst]
    congr 1
    funext index
    exact Fin.elim0 index
  have leftTerm : Term.subst sigma
      (partitionLeftDefinition.equationLeft partitionEmptyConstructor) =
      partitionLeftAt (partEmptyTerm (V := V)) := by
    rw [subst_equationLeft (definition := partitionLeftDefinition)
      partitionEmptyConstructor sigma (partEmptyTerm (V := V)) recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (partitionLeftDefinition.parameterTerm
            partitionEmptyConstructor parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    exact partitionLeftPlan_call (partEmptyTerm (V := V))
  have rightTerm : Term.subst sigma
      (partitionLeftDefinition.equation partitionEmptyConstructor).right =
      nil (V := V) := by
    change Term.subst sigma (partitionLeftRhs partitionEmptyConstructor) =
      nil (V := V)
    dsimp only [partitionLeftRhs, partitionEmptyConstructor]
    exact subst_nilExpr sigma
  rw [leftTerm, rightTerm] at raw
  exact raw

theorem partitionEmptyRight_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} :
    JointDerives evidenceFamily mode H
      (.eq (partitionRightAt (partEmptyTerm (V := V))) (nil (V := V))) := by
  let fields : (field : Fin
      (grammar.grammar.fields partitionEmptyConstructor).length) ->
      Term sig V
        (grammar.grammar.fields partitionEmptyConstructor)[field] :=
    fun index => nomatch index
  let parameters : (parameter : Fin
      partitionRightDefinition.plan.parameterSorts.length) ->
      Term sig V partitionRightDefinition.plan.parameterSorts[parameter] :=
    noParameters (V := V)
  let sigma := partitionRightDefinition.instanceSub
    partitionEmptyConstructor fields parameters
  have raw := partitionRightInstance (mode := mode) (H := H) (V := V)
    partitionEmptyConstructor fields parameters
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (partitionRightDefinition.equationLeft partitionEmptyConstructor))
      (Term.subst sigma
        (partitionRightDefinition.equation partitionEmptyConstructor).right)) at raw
  have recursiveTerm : Term.subst sigma
      (partitionRightDefinition.recursiveArgumentTerm
        partitionEmptyConstructor) = partEmptyTerm (V := V) := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm partEmptyTerm
    simp only [Term.subst]
    congr 1
    funext index
    exact Fin.elim0 index
  have leftTerm : Term.subst sigma
      (partitionRightDefinition.equationLeft partitionEmptyConstructor) =
      partitionRightAt (partEmptyTerm (V := V)) := by
    rw [subst_equationLeft (definition := partitionRightDefinition)
      partitionEmptyConstructor sigma (partEmptyTerm (V := V)) recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (partitionRightDefinition.parameterTerm
            partitionEmptyConstructor parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    exact partitionRightPlan_call (partEmptyTerm (V := V))
  have rightTerm : Term.subst sigma
      (partitionRightDefinition.equation partitionEmptyConstructor).right =
      nil (V := V) := by
    change Term.subst sigma (partitionRightRhs partitionEmptyConstructor) =
      nil (V := V)
    dsimp only [partitionRightRhs, partitionEmptyConstructor]
    exact subst_nilExpr sigma
  rw [leftTerm, rightTerm] at raw
  exact raw

theorem partitionLeftSource_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (rest : Expr V .partition) :
    JointDerives evidenceFamily mode H
      (.eq (partitionSourceAt (partLeftTerm head rest))
        (cons head (partitionSourceAt rest))) := by
  let fields := partitionLeftFields head rest
  let parameters : (parameter : Fin
      partitionSourceDefinition.plan.parameterSorts.length) ->
      Term sig V partitionSourceDefinition.plan.parameterSorts[parameter] :=
    noParameters (V := V)
  let sigma := partitionSourceDefinition.instanceSub
    partitionLeftConstructor fields parameters
  have raw := partitionSourceInstance (mode := mode) (H := H) (V := V)
    partitionLeftConstructor fields parameters
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (partitionSourceDefinition.equationLeft partitionLeftConstructor))
      (Term.subst sigma
        (partitionSourceDefinition.equation partitionLeftConstructor).right)) at raw
  have recursiveTerm : Term.subst sigma
      (partitionSourceDefinition.recursiveArgumentTerm
        partitionLeftConstructor) = partLeftTerm head rest := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm partLeftTerm
    simp only [Term.subst]
    congr 1
    funext field
    change Sub.ofScope
      (grammar.grammar.fields partitionLeftConstructor ++ [])
      (Sub.appendTerms (grammar.grammar.fields partitionLeftConstructor) []
        fields parameters)
      (grammar.grammar.fields partitionLeftConstructor)[field]
      (Var.inPrefix (V := [])
        (grammar.grammar.fields partitionLeftConstructor) field) = _
    rw [Sub.ofScope_appendTerms_inPrefix]
    match field with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ => rfl
  have leftTerm : Term.subst sigma
      (partitionSourceDefinition.equationLeft partitionLeftConstructor) =
      partitionSourceAt (partLeftTerm head rest) := by
    rw [subst_equationLeft (definition := partitionSourceDefinition)
      partitionLeftConstructor sigma (partLeftTerm head rest) recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (partitionSourceDefinition.parameterTerm
            partitionLeftConstructor parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    exact partitionSourcePlan_call (partLeftTerm head rest)
  have rightTerm : Term.subst sigma
      (partitionSourceDefinition.equation partitionLeftConstructor).right =
      cons head (partitionSourceAt rest) := by
    have rhsLeft : partitionSourceRhs partitionLeftConstructor =
        cons (field [item, .partition] 0)
          (callPartitionSource (field [item, .partition] 1)) := rfl
    change Term.subst sigma (partitionSourceRhs partitionLeftConstructor) = _
    rw [rhsLeft, subst_cons, subst_callPartitionSource]
    congr 1
  rw [leftTerm, rightTerm] at raw
  exact raw

theorem partitionLeftLeft_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (rest : Expr V .partition) :
    JointDerives evidenceFamily mode H
      (.eq (partitionLeftAt (partLeftTerm head rest))
        (cons head (partitionLeftAt rest))) := by
  let fields := partitionLeftFields head rest
  let parameters : (parameter : Fin
      partitionLeftDefinition.plan.parameterSorts.length) ->
      Term sig V partitionLeftDefinition.plan.parameterSorts[parameter] :=
    noParameters (V := V)
  let sigma := partitionLeftDefinition.instanceSub
    partitionLeftConstructor fields parameters
  have raw := partitionLeftInstance (mode := mode) (H := H) (V := V)
    partitionLeftConstructor fields parameters
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (partitionLeftDefinition.equationLeft partitionLeftConstructor))
      (Term.subst sigma
        (partitionLeftDefinition.equation partitionLeftConstructor).right)) at raw
  have recursiveTerm : Term.subst sigma
      (partitionLeftDefinition.recursiveArgumentTerm
        partitionLeftConstructor) = partLeftTerm head rest := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm partLeftTerm
    simp only [Term.subst]
    congr 1
    funext field
    change Sub.ofScope
      (grammar.grammar.fields partitionLeftConstructor ++ [])
      (Sub.appendTerms (grammar.grammar.fields partitionLeftConstructor) []
        fields parameters)
      (grammar.grammar.fields partitionLeftConstructor)[field]
      (Var.inPrefix (V := [])
        (grammar.grammar.fields partitionLeftConstructor) field) = _
    rw [Sub.ofScope_appendTerms_inPrefix]
    match field with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ => rfl
  have leftTerm : Term.subst sigma
      (partitionLeftDefinition.equationLeft partitionLeftConstructor) =
      partitionLeftAt (partLeftTerm head rest) := by
    rw [subst_equationLeft (definition := partitionLeftDefinition)
      partitionLeftConstructor sigma (partLeftTerm head rest) recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (partitionLeftDefinition.parameterTerm
            partitionLeftConstructor parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    exact partitionLeftPlan_call (partLeftTerm head rest)
  have rightTerm : Term.subst sigma
      (partitionLeftDefinition.equation partitionLeftConstructor).right =
      cons head (partitionLeftAt rest) := by
    have rhsLeft : partitionLeftRhs partitionLeftConstructor =
        cons (field [item, .partition] 0)
          (callPartitionLeft (field [item, .partition] 1)) := rfl
    change Term.subst sigma (partitionLeftRhs partitionLeftConstructor) = _
    rw [rhsLeft, subst_cons, subst_callPartitionLeft]
    congr 1
  rw [leftTerm, rightTerm] at raw
  exact raw

theorem partitionLeftRight_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (rest : Expr V .partition) :
    JointDerives evidenceFamily mode H
      (.eq (partitionRightAt (partLeftTerm head rest))
        (partitionRightAt rest)) := by
  let fields := partitionLeftFields head rest
  let parameters : (parameter : Fin
      partitionRightDefinition.plan.parameterSorts.length) ->
      Term sig V partitionRightDefinition.plan.parameterSorts[parameter] :=
    noParameters (V := V)
  let sigma := partitionRightDefinition.instanceSub
    partitionLeftConstructor fields parameters
  have raw := partitionRightInstance (mode := mode) (H := H) (V := V)
    partitionLeftConstructor fields parameters
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (partitionRightDefinition.equationLeft partitionLeftConstructor))
      (Term.subst sigma
        (partitionRightDefinition.equation partitionLeftConstructor).right)) at raw
  have recursiveTerm : Term.subst sigma
      (partitionRightDefinition.recursiveArgumentTerm
        partitionLeftConstructor) = partLeftTerm head rest := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm partLeftTerm
    simp only [Term.subst]
    congr 1
    funext field
    change Sub.ofScope
      (grammar.grammar.fields partitionLeftConstructor ++ [])
      (Sub.appendTerms (grammar.grammar.fields partitionLeftConstructor) []
        fields parameters)
      (grammar.grammar.fields partitionLeftConstructor)[field]
      (Var.inPrefix (V := [])
        (grammar.grammar.fields partitionLeftConstructor) field) = _
    rw [Sub.ofScope_appendTerms_inPrefix]
    match field with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ => rfl
  have leftTerm : Term.subst sigma
      (partitionRightDefinition.equationLeft partitionLeftConstructor) =
      partitionRightAt (partLeftTerm head rest) := by
    rw [subst_equationLeft (definition := partitionRightDefinition)
      partitionLeftConstructor sigma (partLeftTerm head rest) recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (partitionRightDefinition.parameterTerm
            partitionLeftConstructor parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    exact partitionRightPlan_call (partLeftTerm head rest)
  have rightTerm : Term.subst sigma
      (partitionRightDefinition.equation partitionLeftConstructor).right =
      partitionRightAt rest := by
    have rhsLeft : partitionRightRhs partitionLeftConstructor =
        callPartitionRight (field [item, .partition] 1) := rfl
    change Term.subst sigma (partitionRightRhs partitionLeftConstructor) = _
    rw [rhsLeft, subst_callPartitionRight]
    rfl
  rw [leftTerm, rightTerm] at raw
  exact raw

theorem partitionRightSource_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (rest : Expr V .partition) :
    JointDerives evidenceFamily mode H
      (.eq (partitionSourceAt (partRightTerm head rest))
        (cons head (partitionSourceAt rest))) := by
  let fields := partitionRightFields head rest
  let parameters : (parameter : Fin
      partitionSourceDefinition.plan.parameterSorts.length) ->
      Term sig V partitionSourceDefinition.plan.parameterSorts[parameter] :=
    noParameters (V := V)
  let sigma := partitionSourceDefinition.instanceSub
    partitionRightConstructor fields parameters
  have raw := partitionSourceInstance (mode := mode) (H := H) (V := V)
    partitionRightConstructor fields parameters
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (partitionSourceDefinition.equationLeft partitionRightConstructor))
      (Term.subst sigma
        (partitionSourceDefinition.equation partitionRightConstructor).right)) at raw
  have recursiveTerm : Term.subst sigma
      (partitionSourceDefinition.recursiveArgumentTerm
        partitionRightConstructor) = partRightTerm head rest := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm partRightTerm
    simp only [Term.subst]
    congr 1
    funext field
    change Sub.ofScope
      (grammar.grammar.fields partitionRightConstructor ++ [])
      (Sub.appendTerms (grammar.grammar.fields partitionRightConstructor) []
        fields parameters)
      (grammar.grammar.fields partitionRightConstructor)[field]
      (Var.inPrefix (V := [])
        (grammar.grammar.fields partitionRightConstructor) field) = _
    rw [Sub.ofScope_appendTerms_inPrefix]
    match field with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ => rfl
  have leftTerm : Term.subst sigma
      (partitionSourceDefinition.equationLeft partitionRightConstructor) =
      partitionSourceAt (partRightTerm head rest) := by
    rw [subst_equationLeft (definition := partitionSourceDefinition)
      partitionRightConstructor sigma (partRightTerm head rest) recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (partitionSourceDefinition.parameterTerm
            partitionRightConstructor parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    exact partitionSourcePlan_call (partRightTerm head rest)
  have rightTerm : Term.subst sigma
      (partitionSourceDefinition.equation partitionRightConstructor).right =
      cons head (partitionSourceAt rest) := by
    have rhsRight : partitionSourceRhs partitionRightConstructor =
        cons (field [item, .partition] 0)
          (callPartitionSource (field [item, .partition] 1)) := rfl
    change Term.subst sigma (partitionSourceRhs partitionRightConstructor) = _
    rw [rhsRight, subst_cons, subst_callPartitionSource]
    congr 1
  rw [leftTerm, rightTerm] at raw
  exact raw

theorem partitionRightLeft_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (rest : Expr V .partition) :
    JointDerives evidenceFamily mode H
      (.eq (partitionLeftAt (partRightTerm head rest))
        (partitionLeftAt rest)) := by
  let fields := partitionRightFields head rest
  let parameters : (parameter : Fin
      partitionLeftDefinition.plan.parameterSorts.length) ->
      Term sig V partitionLeftDefinition.plan.parameterSorts[parameter] :=
    noParameters (V := V)
  let sigma := partitionLeftDefinition.instanceSub
    partitionRightConstructor fields parameters
  have raw := partitionLeftInstance (mode := mode) (H := H) (V := V)
    partitionRightConstructor fields parameters
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (partitionLeftDefinition.equationLeft partitionRightConstructor))
      (Term.subst sigma
        (partitionLeftDefinition.equation partitionRightConstructor).right)) at raw
  have recursiveTerm : Term.subst sigma
      (partitionLeftDefinition.recursiveArgumentTerm
        partitionRightConstructor) = partRightTerm head rest := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm partRightTerm
    simp only [Term.subst]
    congr 1
    funext field
    change Sub.ofScope
      (grammar.grammar.fields partitionRightConstructor ++ [])
      (Sub.appendTerms (grammar.grammar.fields partitionRightConstructor) []
        fields parameters)
      (grammar.grammar.fields partitionRightConstructor)[field]
      (Var.inPrefix (V := [])
        (grammar.grammar.fields partitionRightConstructor) field) = _
    rw [Sub.ofScope_appendTerms_inPrefix]
    match field with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ => rfl
  have leftTerm : Term.subst sigma
      (partitionLeftDefinition.equationLeft partitionRightConstructor) =
      partitionLeftAt (partRightTerm head rest) := by
    rw [subst_equationLeft (definition := partitionLeftDefinition)
      partitionRightConstructor sigma (partRightTerm head rest) recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (partitionLeftDefinition.parameterTerm
            partitionRightConstructor parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    exact partitionLeftPlan_call (partRightTerm head rest)
  have rightTerm : Term.subst sigma
      (partitionLeftDefinition.equation partitionRightConstructor).right =
      partitionLeftAt rest := by
    have rhsRight : partitionLeftRhs partitionRightConstructor =
        callPartitionLeft (field [item, .partition] 1) := rfl
    change Term.subst sigma (partitionLeftRhs partitionRightConstructor) = _
    rw [rhsRight, subst_callPartitionLeft]
    rfl
  rw [leftTerm, rightTerm] at raw
  exact raw

theorem partitionRightRight_equation {mode : RMode} {V : List Kind}
    {H : List (Form sig V)} (head : Expr V item)
    (rest : Expr V .partition) :
    JointDerives evidenceFamily mode H
      (.eq (partitionRightAt (partRightTerm head rest))
        (cons head (partitionRightAt rest))) := by
  let fields := partitionRightFields head rest
  let parameters : (parameter : Fin
      partitionRightDefinition.plan.parameterSorts.length) ->
      Term sig V partitionRightDefinition.plan.parameterSorts[parameter] :=
    noParameters (V := V)
  let sigma := partitionRightDefinition.instanceSub
    partitionRightConstructor fields parameters
  have raw := partitionRightInstance (mode := mode) (H := H) (V := V)
    partitionRightConstructor fields parameters
  change JointDerives evidenceFamily mode H
    (.eq (Term.subst sigma
      (partitionRightDefinition.equationLeft partitionRightConstructor))
      (Term.subst sigma
        (partitionRightDefinition.equation partitionRightConstructor).right)) at raw
  have recursiveTerm : Term.subst sigma
      (partitionRightDefinition.recursiveArgumentTerm
        partitionRightConstructor) = partRightTerm head rest := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [cast_eq]
    unfold Form.constructorTerm partRightTerm
    simp only [Term.subst]
    congr 1
    funext field
    change Sub.ofScope
      (grammar.grammar.fields partitionRightConstructor ++ [])
      (Sub.appendTerms (grammar.grammar.fields partitionRightConstructor) []
        fields parameters)
      (grammar.grammar.fields partitionRightConstructor)[field]
      (Var.inPrefix (V := [])
        (grammar.grammar.fields partitionRightConstructor) field) = _
    rw [Sub.ofScope_appendTerms_inPrefix]
    match field with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ => rfl
  have leftTerm : Term.subst sigma
      (partitionRightDefinition.equationLeft partitionRightConstructor) =
      partitionRightAt (partRightTerm head rest) := by
    rw [subst_equationLeft (definition := partitionRightDefinition)
      partitionRightConstructor sigma (partRightTerm head rest) recursiveTerm]
    have parameterAgree : (fun parameter => Term.subst sigma
          (partitionRightDefinition.parameterTerm
            partitionRightConstructor parameter)) =
        (fun parameter => nomatch parameter) := by
      funext parameter
      exact Fin.elim0 parameter
    rw [parameterAgree]
    exact partitionRightPlan_call (partRightTerm head rest)
  have rightTerm : Term.subst sigma
      (partitionRightDefinition.equation partitionRightConstructor).right =
      cons head (partitionRightAt rest) := by
    have rhsRight : partitionRightRhs partitionRightConstructor =
        cons (field [item, .partition] 0)
          (callPartitionRight (field [item, .partition] 1)) := rfl
    change Term.subst sigma (partitionRightRhs partitionRightConstructor) = _
    rw [rhsRight, subst_cons, subst_callPartitionRight]
    congr 1
  rw [leftTerm, rightTerm] at raw
  exact raw

end Logic.Reasoning.Specification.Propositional.PermutationTheory
