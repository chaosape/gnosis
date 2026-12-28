import Logic.Reasoning.Specification.Propositional.ProofCheck.Formulas

/-! Local proof laws proved inside R over the shared checker family.

The proofs use only the checked R12 equations and the ordinary R rules. Lean
evaluation is used only to check decidable syntax equalities in this module;
it is not introduced as an object-logic axiom. -/

namespace Logic.Reasoning.Specification.Propositional.ProofCheck

open Logic.Reasoning

abbrev identityProofIndex : proofCheckerFamily.Index := Fin.mk 26 (by decide)
abbrev exchangeProofIndex : proofCheckerFamily.Index := Fin.mk 26 (by decide)
abbrev tensorProofIndex : proofCheckerFamily.Index := Fin.mk 26 (by decide)
abbrev malformedProofIndex : proofCheckerFamily.Index := Fin.mk 26 (by decide)

abbrev heightIdentityIndex : proofCheckerFamily.Index := Fin.mk 27 (by decide)
abbrev heightExchangeIndex : proofCheckerFamily.Index := Fin.mk 27 (by decide)
abbrev heightTensorIndex : proofCheckerFamily.Index := Fin.mk 27 (by decide)
abbrev heightMalformedIndex : proofCheckerFamily.Index := Fin.mk 27 (by decide)

abbrev proofIdentityConstructor :
    description.ConstructorAt proofCheckDefinition.recursiveSort :=
  (Subtype.mk .proofIdentity rfl)

abbrev proofExchangeConstructor :
    description.ConstructorAt proofCheckDefinition.recursiveSort :=
  (Subtype.mk .proofExchange rfl)

abbrev proofTensorConstructor :
    description.ConstructorAt proofCheckDefinition.recursiveSort :=
  (Subtype.mk .proofTensorRight rfl)

abbrev proofMalformedConstructor :
    description.ConstructorAt proofCheckDefinition.recursiveSort :=
  (Subtype.mk .proofMalformed rfl)

abbrev heightIdentityConstructor :
    description.ConstructorAt proofHeightDefinition.recursiveSort :=
  (Subtype.mk .proofIdentity rfl)

abbrev heightExchangeConstructor :
    description.ConstructorAt proofHeightDefinition.recursiveSort :=
  (Subtype.mk .proofExchange rfl)

abbrev heightTensorConstructor :
    description.ConstructorAt proofHeightDefinition.recursiveSort :=
  (Subtype.mk .proofTensorRight rfl)

abbrev heightMalformedConstructor :
    description.ConstructorAt proofHeightDefinition.recursiveSort :=
  (Subtype.mk .proofMalformed rfl)

def identityFields {V : List SortCode} (mode : Expr V .mode)
    (context : Expr V .context) (formula : Expr V .formula) :
    (field : Fin (description.grammar.fields proofIdentityConstructor).length) ->
      Term signature V (description.grammar.fields proofIdentityConstructor)[field] :=
  at3 mode context formula

def heightIdentityFields {V : List SortCode} (mode : Expr V .mode)
    (context : Expr V .context) (formula : Expr V .formula) :
    (field : Fin (description.grammar.fields heightIdentityConstructor).length) ->
      Term signature V (description.grammar.fields heightIdentityConstructor)[field] :=
  at3 mode context formula

def heightExchangeFields {V : List SortCode} (mode : Expr V .mode)
    (context : Expr V .context) (formula : Expr V .formula)
    (child : Expr V .proof) (witness : Expr V .witness) :
    (field : Fin (description.grammar.fields heightExchangeConstructor).length) ->
      Term signature V (description.grammar.fields heightExchangeConstructor)[field] :=
  at5 mode context formula child witness

def heightTensorFields {V : List SortCode} (mode : Expr V .mode)
    (context : Expr V .context) (formula : Expr V .formula)
    (left right : Expr V .proof) :
    (field : Fin (description.grammar.fields heightTensorConstructor).length) ->
      Term signature V (description.grammar.fields heightTensorConstructor)[field] :=
  at5 mode context formula left right

def heightMalformedFields {V : List SortCode} (mode : Expr V .mode)
    (context : Expr V .context) (formula : Expr V .formula) :
    (field : Fin (description.grammar.fields heightMalformedConstructor).length) ->
      Term signature V (description.grammar.fields heightMalformedConstructor)[field] :=
  at3 mode context formula

def exchangeFields {V : List SortCode} (mode : Expr V .mode)
    (context : Expr V .context) (formula : Expr V .formula)
    (child : Expr V .proof) (witness : Expr V .witness) :
    (field : Fin (description.grammar.fields proofExchangeConstructor).length) ->
      Term signature V (description.grammar.fields proofExchangeConstructor)[field] :=
  at5 mode context formula child witness

def tensorFields {V : List SortCode} (mode : Expr V .mode)
    (context : Expr V .context) (formula : Expr V .formula)
    (left right : Expr V .proof) :
    (field : Fin (description.grammar.fields proofTensorConstructor).length) ->
      Term signature V (description.grammar.fields proofTensorConstructor)[field] :=
  at5 mode context formula left right

def malformedFields {V : List SortCode} (mode : Expr V .mode)
    (context : Expr V .context) (formula : Expr V .formula) :
    (field : Fin (description.grammar.fields proofMalformedConstructor).length) ->
      Term signature V (description.grammar.fields proofMalformedConstructor)[field] :=
  at3 mode context formula

def noParameters {V : List SortCode} :
    (parameter : Fin proofCheckDefinition.plan.parameterSorts.length) ->
      Term signature V proofCheckDefinition.plan.parameterSorts[parameter] := at0

def noHeightParameters {V : List SortCode} :
    (parameter : Fin proofHeightDefinition.plan.parameterSorts.length) ->
      Term signature V proofHeightDefinition.plan.parameterSorts[parameter] := at0

private theorem instanceSub_inPrefix
    {definition : FunctionDefinition description}
    (constructor : description.ConstructorAt definition.recursiveSort)
    {V : List SortCode}
    (fields : (index : Fin (description.grammar.fields constructor).length) ->
      Term signature V (description.grammar.fields constructor)[index])
    (parameters : (parameter : Fin
      definition.plan.parameterSorts.length) ->
      Term signature V definition.plan.parameterSorts[parameter])
    (index : Fin (description.grammar.fields constructor).length) :
    Term.subst (definition.instanceSub constructor fields parameters)
      (.var (Var.inPrefix (V := definition.plan.parameterSorts)
        (description.grammar.fields constructor) index)) = fields index := by
  unfold FunctionDefinition.instanceSub Term.subst
  exact Sub.ofScope_appendTerms_inPrefix
    (description.grammar.fields constructor)
    definition.plan.parameterSorts fields parameters index

private theorem instanceSub_under
    {definition : FunctionDefinition description}
    (constructor : description.ConstructorAt definition.recursiveSort)
    {V : List SortCode}
    (fields : (index : Fin (description.grammar.fields constructor).length) ->
      Term signature V (description.grammar.fields constructor)[index])
    (parameters : (parameter : Fin
      definition.plan.parameterSorts.length) ->
      Term signature V definition.plan.parameterSorts[parameter])
    (index : Fin definition.plan.parameterSorts.length) :
    Term.subst (definition.instanceSub constructor fields parameters)
      (.var (Var.under (description.grammar.fields constructor)
        (Var.indexed definition.plan.parameterSorts index))) = parameters index := by
  unfold FunctionDefinition.instanceSub Term.subst
  rw [Sub.ofScope_appendTerms_under]
  exact Sub.ofScope_indexed definition.plan.parameterSorts parameters index

private theorem instanceSub_field
    {definition : FunctionDefinition description}
    (constructor : description.ConstructorAt definition.recursiveSort)
    {V : List SortCode}
    (fields : (index : Fin (description.grammar.fields constructor).length) ->
      Term signature V (description.grammar.fields constructor)[index])
    (parameters : (parameter : Fin
      definition.plan.parameterSorts.length) ->
      Term signature V definition.plan.parameterSorts[parameter])
    (index : Fin (description.grammar.fields constructor).length) :
    Term.subst (definition.instanceSub constructor fields parameters)
      (fieldTerm (params := definition.plan.parameterSorts)
        constructor index) = fields index := by
  unfold fieldTerm
  exact instanceSub_inPrefix (definition := definition)
    constructor fields parameters index

private theorem subst_operationCall {V W : List SortCode}
    (sigma : Sub signature V W) (operation : Operation)
    (arguments : (index : Fin (operationFields operation).length) ->
      Term signature V (operationFields operation)[index]) :
    Term.subst sigma
        (Term.apply (signature := signature) (Fn.op operation) arguments) =
      Term.apply (signature := signature) (Fn.op operation)
        (fun index => Term.subst sigma (arguments index)) := by
  rfl

private theorem subst_constructorCall {V W : List SortCode}
    (sigma : Sub signature V W) (constructor : Constructor)
    (arguments : (index : Fin (constructorFields constructor).length) ->
      Term signature V (constructorFields constructor)[index]) :
    Term.subst sigma
        (Term.apply (signature := signature) (Fn.ctor constructor) arguments) =
      Term.apply (signature := signature) (Fn.ctor constructor)
        (fun index => Term.subst sigma (arguments index)) := by
  rfl

private theorem subst_verdictAndCall {V W : List SortCode}
    (sigma : Sub signature V W) (left right : Term signature V .verdict) :
    Term.subst sigma (verdictAndCall left right) =
      verdictAndCall (Term.subst sigma left) (Term.subst sigma right) := by
  unfold verdictAndCall
  simp only [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem subst_proofCheckCall {V W : List SortCode}
    (sigma : Sub signature V W) (proof : Term signature V .proof) :
    Term.subst sigma (proofCheckCall proof) =
      proofCheckCall (Term.subst sigma proof) := by
  unfold proofCheckCall
  simp only [Term.subst]
  congr 1
  funext index
  refine Fin.cases ?_ (fun impossible => nomatch impossible) index
  rfl

private theorem subst_modeEqualCall {V W : List SortCode}
    (sigma : Sub signature V W) (left right : Term signature V .mode) :
    Term.subst sigma (modeEqualCall left right) =
      modeEqualCall (Term.subst sigma left) (Term.subst sigma right) := by
  unfold modeEqualCall
  simp only [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem subst_proofModeCall {V W : List SortCode}
    (sigma : Sub signature V W) (proof : Term signature V .proof) :
    Term.subst sigma (proofModeCall proof) =
      proofModeCall (Term.subst sigma proof) := by
  unfold proofModeCall
  simp only [Term.subst]
  congr 1
  funext index
  refine Fin.cases ?_ (fun impossible => nomatch impossible) index
  rfl

private theorem subst_formulaEqualCall {V W : List SortCode}
    (sigma : Sub signature V W) (left right : Term signature V .formula) :
    Term.subst sigma (formulaEqualCall left right) =
      formulaEqualCall (Term.subst sigma left) (Term.subst sigma right) := by
  unfold formulaEqualCall
  simp only [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem subst_formulaTensorCall {V W : List SortCode}
    (sigma : Sub signature V W) (left right : Term signature V .formula) :
    Term.subst sigma (formulaTensorCall left right) =
      formulaTensorCall (Term.subst sigma left) (Term.subst sigma right) := by
  unfold formulaTensorCall
  simp only [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem subst_proofFormulaCall {V W : List SortCode}
    (sigma : Sub signature V W) (proof : Term signature V .proof) :
    Term.subst sigma (proofFormulaCall proof) =
      proofFormulaCall (Term.subst sigma proof) := by
  unfold proofFormulaCall
  simp only [Term.subst]
  congr 1
  funext index
  refine Fin.cases ?_ (fun impossible => nomatch impossible) index
  rfl

private theorem subst_contextEqualCall {V W : List SortCode}
    (sigma : Sub signature V W) (left right : Term signature V .context) :
    Term.subst sigma (contextEqualCall left right) =
      contextEqualCall (Term.subst sigma left) (Term.subst sigma right) := by
  unfold contextEqualCall
  simp only [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem subst_contextAppendCall {V W : List SortCode}
    (sigma : Sub signature V W) (left right : Term signature V .context) :
    Term.subst sigma (contextAppendCall left right) =
      contextAppendCall (Term.subst sigma left) (Term.subst sigma right) := by
  unfold contextAppendCall
  simp only [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem subst_proofContextCall {V W : List SortCode}
    (sigma : Sub signature V W) (proof : Term signature V .proof) :
    Term.subst sigma (proofContextCall proof) =
      proofContextCall (Term.subst sigma proof) := by
  unfold proofContextCall
  simp only [Term.subst]
  congr 1
  funext index
  refine Fin.cases ?_ (fun impossible => nomatch impossible) index
  rfl

private theorem subst_equationLeft
    {definition : FunctionDefinition description}
    (constructor : description.ConstructorAt definition.recursiveSort) {W : List SortCode}
    (sigma : Sub signature (definition.fieldScope constructor) W)
    (recursive : Term signature W definition.recursiveSort)
    (recursiveEq : Term.subst sigma
      (definition.recursiveArgumentTerm constructor) = recursive) :
    Term.subst sigma (definition.equationLeft constructor) =
      definition.plan.callTerm recursive
        (fun parameter => Term.subst sigma
          (definition.parameterTerm constructor parameter)) := by
  unfold FunctionDefinition.equationLeft
  rw [ArgumentPlan.callTerm_subst, recursiveEq]

private theorem recursiveArgument_subst
    {definition : FunctionDefinition description}
    (constructor : description.ConstructorAt definition.recursiveSort)
    {V : List SortCode}
    (fields : (index : Fin (description.grammar.fields constructor).length) ->
      Term signature V (description.grammar.fields constructor)[index])
    (parameters : (parameter : Fin
      definition.plan.parameterSorts.length) ->
      Term signature V definition.plan.parameterSorts[parameter]) :
    Term.subst (definition.instanceSub constructor fields parameters)
      (definition.recursiveArgumentTerm constructor) =
      cast (congrArg (Term signature V) constructor.property)
        (Term.apply (signature := signature)
          (description.function constructor.val) fields) := by
  unfold FunctionDefinition.recursiveArgumentTerm
  rw [Term.subst_cast]
  case same => exact constructor.property
  congr 1
  unfold Form.constructorTerm
  simp only [Term.subst]
  congr 1
  funext index
  exact instanceSub_inPrefix (definition := definition)
    constructor fields parameters index

private theorem proofHeightCall_cast {V : List SortCode}
    (proof : Term signature V proofHeightDefinition.recursiveSort) :
    proofHeightCall (proof := proof) =
      Term.apply (signature := signature) (Fn.op .proofHeight)
        (at1 (cast (congrArg (Term signature V)
          (rfl : proofHeightDefinition.recursiveSort = SortCode.proof)) proof)) := by
  rfl

private theorem subst_labelSucc {V W : List SortCode}
    (sigma : Sub signature V W) (previous : Term signature V .label) :
    Term.subst sigma (labelSucc previous) =
      labelSucc (Term.subst sigma previous) := by
  unfold labelSucc
  simp only [Term.subst]
  congr 1
  funext index
  refine Fin.cases ?_ (fun impossible => nomatch impossible) index
  rfl

private theorem subst_proofHeightCall {V W : List SortCode}
    (sigma : Sub signature V W) (proof : Term signature V .proof) :
    Term.subst sigma (proofHeightCall proof) =
      proofHeightCall (Term.subst sigma proof) := by
  unfold proofHeightCall
  simp only [Term.subst]
  congr 1
  funext index
  refine Fin.cases ?_ (fun impossible => nomatch impossible) index
  rfl

private theorem subst_labelMaxCall {V W : List SortCode}
    (sigma : Sub signature V W) (left right : Term signature V .label) :
    Term.subst sigma (labelMaxCall left right) =
      labelMaxCall (Term.subst sigma left) (Term.subst sigma right) := by
  unfold labelMaxCall
  simp only [Term.subst]
  congr 1
  funext index
  match index with
  | Fin.mk 0 _ => rfl
  | Fin.mk 1 _ => rfl

private theorem proofCheckPlan_callTerm_eq {V : List SortCode}
    (proof : Term signature V .proof) :
    proofCheckDefinition.plan.callTerm proof noParameters =
      proofCheckCall proof := by
  change proofCheckPlanLocal.callTerm proof noParameters = proofCheckCall proof
  simp [ArgumentPlan.callTerm]
  congr 1
  funext index
  refine Fin.cases ?_ (fun impossible => nomatch impossible) index
  rfl

private theorem proofHeightPlan_callTerm_eq {V : List SortCode}
    (proof : Term signature V .proof) :
    proofHeightDefinition.plan.callTerm proof noParameters =
      proofHeightCall proof := by
  change proofHeightPlanLocal.callTerm proof noParameters = proofHeightCall proof
  simp [ArgumentPlan.callTerm]
  congr 1
  funext index
  refine Fin.cases ?_ (fun impossible => nomatch impossible) index
  rfl

theorem proofCheckIdentity_equation {mode : RMode} {V : List SortCode}
    {H : List (Form signature V)}
    (m : Expr V .mode) (c : Expr V .context) (f : Expr V .formula) :
    JointDerives proofCheckerFamily mode H
      (.eq (proofCheckCall (proofIdentity m c f))
        (contextEqualCall c (cons f nil))) := by
  let fieldTerms := identityFields m c f
  let parameters := noParameters (V := V)
  have raw := JointDerives.equationInstance (family := proofCheckerFamily)
    (mode := mode) (H := H) (V := V) identityProofIndex
    proofIdentityConstructor fieldTerms parameters
  change JointDerives proofCheckerFamily mode H
    ((entryAt identityProofIndex).definition.equationInstance
      proofIdentityConstructor fieldTerms parameters) at raw
  change JointDerives proofCheckerFamily mode H
    (proofCheckDefinition.equationInstance proofIdentityConstructor
      fieldTerms parameters) at raw
  rw [FunctionDefinition.equationInstance_eq] at raw
  let sigma := proofCheckDefinition.instanceSub proofIdentityConstructor
    fieldTerms parameters
  have recursiveSubstitution : Term.subst sigma
      (proofCheckDefinition.recursiveArgumentTerm proofIdentityConstructor) =
      proofIdentity m c f := by
    unfold FunctionDefinition.recursiveArgumentTerm
    change Term.subst sigma
        (cast (congrArg
          (Term signature (proofCheckDefinition.fieldScope proofIdentityConstructor))
          (rfl : description.resultSort proofIdentityConstructor.val = SortCode.proof))
          (Form.constructorTerm (V := proofCheckDefinition.plan.parameterSorts)
            description proofIdentityConstructor.val)) = proofIdentity m c f
    rw [Term.subst_cast]
    case same => rfl
    simp only [Form.constructorTerm, Term.subst]
    have sortEq : signature.functionResult (description.function proofIdentityConstructor.val) =
        description.resultSort proofIdentityConstructor.val := rfl
    rw [cast_eq (h := congrArg (Term signature V) sortEq)]
    congr 1
    funext index
    exact instanceSub_inPrefix (definition := proofCheckDefinition)
      proofIdentityConstructor
      fieldTerms parameters index
  have leftSubstitution : Term.subst sigma
      (proofCheckDefinition.equationLeft proofIdentityConstructor) =
      proofCheckCall (proofIdentity m c f) := by
    unfold FunctionDefinition.equationLeft
    rw [ArgumentPlan.callTerm_subst]
    change proofCheckDefinition.plan.callTerm
      (Term.subst sigma
        (proofCheckDefinition.recursiveArgumentTerm proofIdentityConstructor))
      (fun index => Term.subst sigma
        (proofCheckDefinition.parameterTerm proofIdentityConstructor index)) = _
    rw [recursiveSubstitution]
    exact proofCheckPlan_callTerm_eq (proofIdentity m c f)
  have rightSubstitution : Term.subst sigma
      (proofCheckDefinition.equation proofIdentityConstructor).right =
      contextEqualCall c (cons f nil) := by
    change Term.subst sigma proofCheckIdentityRight = _
    unfold proofCheckIdentityRight contextEqualCall contextConsCall nil
    simp only [Term.subst, at2]
    congr 1
    funext index
    match index with
    | Fin.mk 0 _ =>
        change Term.subst sigma
          (.var (Var.inPrefix (V := proofCheckDefinition.plan.parameterSorts)
            (description.grammar.fields proofIdentityConstructor)
            (Fin.mk 1 (by decide)))) = c
        exact instanceSub_inPrefix (definition := proofCheckDefinition)
          proofIdentityConstructor
          fieldTerms parameters (Fin.mk 1 (by decide))
    | Fin.mk 1 _ =>
        simp only [Term.subst, at2]
        congr 1
        funext inner
        match inner with
        | Fin.mk 0 _ =>
            change Term.subst sigma
              (.var (Var.inPrefix (V := proofCheckDefinition.plan.parameterSorts)
                (description.grammar.fields proofIdentityConstructor)
                (Fin.mk 2 (by decide)))) = f
            exact instanceSub_inPrefix (definition := proofCheckDefinition)
              proofIdentityConstructor
              fieldTerms parameters (Fin.mk 2 (by decide))
        | Fin.mk 1 _ =>
            change Term.subst sigma
              (nil (V := proofCheckDefinition.fieldScope proofIdentityConstructor)) = nil
            unfold nil
            simp only [Term.subst]
            congr 1
            funext impossible
            exact Fin.elim0 impossible
  rw [leftSubstitution, rightSubstitution] at raw
  exact raw

theorem proofCheckTensor_equation {mode : RMode} {V : List SortCode}
    {H : List (Form signature V)}
    (m : Expr V .mode) (c : Expr V .context) (f : Expr V .formula)
    (left right : Expr V .proof) :
    JointDerives proofCheckerFamily mode H
      (.eq (proofCheckCall (proofTensorRight m c f left right))
        (verdictAndCall
          (proofCheckCall left)
          (verdictAndCall
            (proofCheckCall right)
            (verdictAndCall
              (modeEqualCall m (proofModeCall left))
              (verdictAndCall
                (modeEqualCall m (proofModeCall right))
                (verdictAndCall
                  (formulaEqualCall f
                    (formulaTensorCall (proofFormulaCall left)
                      (proofFormulaCall right)))
                  (contextEqualCall c
                    (contextAppendCall (proofContextCall left)
                      (proofContextCall right))))))))) := by
  let fieldTerms := tensorFields m c f left right
  let parameters := noParameters (V := V)
  have raw := JointDerives.equationInstance (family := proofCheckerFamily)
    (mode := mode) (H := H) (V := V) tensorProofIndex
    proofTensorConstructor fieldTerms parameters
  change JointDerives proofCheckerFamily mode H
    ((entryAt tensorProofIndex).definition.equationInstance
      proofTensorConstructor fieldTerms parameters) at raw
  change JointDerives proofCheckerFamily mode H
    (proofCheckDefinition.equationInstance proofTensorConstructor
      fieldTerms parameters) at raw
  rw [FunctionDefinition.equationInstance_eq] at raw
  let sigma := proofCheckDefinition.instanceSub proofTensorConstructor
    fieldTerms parameters
  have recursiveSubstitution : Term.subst sigma
      (proofCheckDefinition.recursiveArgumentTerm proofTensorConstructor) =
      proofTensorRight m c f left right := by
    unfold FunctionDefinition.recursiveArgumentTerm
    change Term.subst sigma
        (cast (congrArg
          (Term signature (proofCheckDefinition.fieldScope proofTensorConstructor))
          (rfl : description.resultSort proofTensorConstructor.val = SortCode.proof))
          (Form.constructorTerm (V := proofCheckDefinition.plan.parameterSorts)
            description proofTensorConstructor.val)) =
      proofTensorRight m c f left right
    rw [Term.subst_cast]
    case same => rfl
    simp only [Form.constructorTerm, Term.subst]
    have sortEq : signature.functionResult
        (description.function proofTensorConstructor.val) =
        description.resultSort proofTensorConstructor.val := rfl
    rw [cast_eq (h := congrArg (Term signature V) sortEq)]
    congr 1
    funext index
    exact instanceSub_inPrefix (definition := proofCheckDefinition)
      proofTensorConstructor fieldTerms parameters index
  have leftSubstitution : Term.subst sigma
      (proofCheckDefinition.equationLeft proofTensorConstructor) =
      proofCheckCall (proofTensorRight m c f left right) := by
    unfold FunctionDefinition.equationLeft
    rw [ArgumentPlan.callTerm_subst]
    change proofCheckDefinition.plan.callTerm
      (Term.subst sigma
        (proofCheckDefinition.recursiveArgumentTerm proofTensorConstructor))
      (fun index => Term.subst sigma
        (proofCheckDefinition.parameterTerm proofTensorConstructor index)) = _
    rw [recursiveSubstitution]
    exact proofCheckPlan_callTerm_eq (proofTensorRight m c f left right)
  have rightSubstitution : Term.subst sigma
      (proofCheckDefinition.equation proofTensorConstructor).right =
      verdictAndCall
        (proofCheckCall left)
        (verdictAndCall
          (proofCheckCall right)
          (verdictAndCall
            (modeEqualCall m (proofModeCall left))
            (verdictAndCall
              (modeEqualCall m (proofModeCall right))
              (verdictAndCall
                (formulaEqualCall f
                  (formulaTensorCall (proofFormulaCall left)
                    (proofFormulaCall right)))
                (contextEqualCall c
                  (contextAppendCall (proofContextCall left)
                    (proofContextCall right))))))) := by
    change Term.subst sigma proofCheckTensorRight = _
    unfold proofCheckTensorRight
    repeat' first
      | erw [subst_verdictAndCall]
      | erw [subst_proofCheckCall]
      | erw [subst_modeEqualCall]
      | erw [subst_proofModeCall]
      | erw [subst_formulaEqualCall]
      | erw [subst_formulaTensorCall]
      | erw [subst_proofFormulaCall]
      | erw [subst_contextEqualCall]
      | erw [subst_contextAppendCall]
      | erw [subst_proofContextCall]
    rfl
  rw [leftSubstitution, rightSubstitution] at raw
  exact raw

theorem proofHeightIdentity_equation {mode : RMode} {V : List SortCode}
    {H : List (Form signature V)}
    (m : Expr V .mode) (c : Expr V .context) (f : Expr V .formula) :
    JointDerives proofCheckerFamily mode H
      (.eq (proofHeightCall (proofIdentity m c f))
        (labelSucc labelZero)) := by
  let fieldTerms := heightIdentityFields m c f
  let parameters := noHeightParameters (V := V)
  have raw := JointDerives.equationInstance (family := proofCheckerFamily)
    (mode := mode) (H := H) (V := V) heightIdentityIndex
    heightIdentityConstructor fieldTerms parameters
  change JointDerives proofCheckerFamily mode H
    ((entryAt heightIdentityIndex).definition.equationInstance
      heightIdentityConstructor fieldTerms parameters) at raw
  change JointDerives proofCheckerFamily mode H
    (proofHeightDefinition.equationInstance heightIdentityConstructor
      fieldTerms parameters) at raw
  rw [FunctionDefinition.equationInstance_eq] at raw
  let sigma := proofHeightDefinition.instanceSub heightIdentityConstructor
    fieldTerms parameters
  have recursiveSubstitution : Term.subst sigma
      (proofHeightDefinition.recursiveArgumentTerm heightIdentityConstructor) =
      proofIdentity m c f := by
    unfold FunctionDefinition.recursiveArgumentTerm
    change Term.subst sigma
        (cast (congrArg
          (Term signature (proofHeightDefinition.fieldScope heightIdentityConstructor))
          (rfl : description.resultSort heightIdentityConstructor.val = SortCode.proof))
          (Form.constructorTerm (V := proofHeightDefinition.plan.parameterSorts)
            description heightIdentityConstructor.val)) = proofIdentity m c f
    rw [Term.subst_cast]
    case same => exact heightIdentityConstructor.property
    simp only [Form.constructorTerm, Term.subst]
    have sortEq : signature.functionResult
        (description.function heightIdentityConstructor.val) =
        description.resultSort heightIdentityConstructor.val := rfl
    rw [cast_eq (h := congrArg (Term signature V) sortEq)]
    congr 1
    funext index
    exact instanceSub_inPrefix (definition := proofHeightDefinition)
      heightIdentityConstructor fieldTerms parameters index
  have leftSubstitution : Term.subst sigma
      (proofHeightDefinition.equationLeft heightIdentityConstructor) =
      proofHeightCall (proofIdentity m c f) := by
    unfold FunctionDefinition.equationLeft
    rw [ArgumentPlan.callTerm_subst]
    change proofHeightDefinition.plan.callTerm
      (Term.subst sigma
        (proofHeightDefinition.recursiveArgumentTerm heightIdentityConstructor))
      (fun index => Term.subst sigma
        (proofHeightDefinition.parameterTerm heightIdentityConstructor index)) = _
    rw [recursiveSubstitution]
    exact proofHeightPlan_callTerm_eq (proofIdentity m c f)
  have rightSubstitution : Term.subst sigma
      (proofHeightDefinition.equation heightIdentityConstructor).right =
      labelSucc labelZero := by
    simp only [proofHeightDefinition, proofHeightIdentityEquation,
      proofHeightLeafRight]
    unfold labelSucc labelZero
    simp only [Term.subst]
    congr 1
    funext index
    refine Fin.cases ?_ (fun impossible => nomatch impossible) index
    change Term.subst sigma labelZero = labelZero
    unfold labelZero
    simp only [Term.subst]
    congr 1
    funext impossible
    exact Fin.elim0 impossible
  rw [leftSubstitution, rightSubstitution] at raw
  exact raw

theorem proofHeightExchange_equation {mode : RMode} {V : List SortCode}
    {H : List (Form signature V)}
    (m : Expr V .mode) (c : Expr V .context) (f : Expr V .formula)
    (child : Expr V .proof) (witness : Expr V .witness) :
    JointDerives proofCheckerFamily mode H
      (.eq (proofHeightCall (proofExchange m c f child witness))
        (labelSucc (proofHeightCall child))) := by
  let fieldTerms := heightExchangeFields m c f child witness
  let parameters := noHeightParameters (V := V)
  have raw := JointDerives.equationInstance (family := proofCheckerFamily)
    (mode := mode) (H := H) (V := V) heightExchangeIndex
    heightExchangeConstructor fieldTerms parameters
  change JointDerives proofCheckerFamily mode H
    ((entryAt heightExchangeIndex).definition.equationInstance
      heightExchangeConstructor fieldTerms parameters) at raw
  change JointDerives proofCheckerFamily mode H
    (proofHeightDefinition.equationInstance heightExchangeConstructor
      fieldTerms parameters) at raw
  rw [FunctionDefinition.equationInstance_eq] at raw
  let sigma := proofHeightDefinition.instanceSub heightExchangeConstructor
    fieldTerms parameters
  have recursiveSubstitution : Term.subst sigma
      (proofHeightDefinition.recursiveArgumentTerm heightExchangeConstructor) =
      proofExchange m c f child witness := by
    unfold FunctionDefinition.recursiveArgumentTerm
    change Term.subst sigma
        (cast (congrArg
          (Term signature (proofHeightDefinition.fieldScope heightExchangeConstructor))
          (rfl : description.resultSort heightExchangeConstructor.val = SortCode.proof))
          (Form.constructorTerm (V := proofHeightDefinition.plan.parameterSorts)
            description heightExchangeConstructor.val)) =
      proofExchange m c f child witness
    rw [Term.subst_cast]
    case same => exact heightExchangeConstructor.property
    simp only [Form.constructorTerm, Term.subst]
    have sortEq : signature.functionResult
        (description.function heightExchangeConstructor.val) =
        description.resultSort heightExchangeConstructor.val := rfl
    rw [cast_eq (h := congrArg (Term signature V) sortEq)]
    congr 1
    funext index
    exact instanceSub_inPrefix (definition := proofHeightDefinition)
      heightExchangeConstructor fieldTerms parameters index
  have leftSubstitution : Term.subst sigma
      (proofHeightDefinition.equationLeft heightExchangeConstructor) =
      proofHeightCall (proofExchange m c f child witness) := by
    unfold FunctionDefinition.equationLeft
    rw [ArgumentPlan.callTerm_subst]
    change proofHeightDefinition.plan.callTerm
      (Term.subst sigma
        (proofHeightDefinition.recursiveArgumentTerm heightExchangeConstructor))
      (fun index => Term.subst sigma
        (proofHeightDefinition.parameterTerm heightExchangeConstructor index)) = _
    rw [recursiveSubstitution]
    exact proofHeightPlan_callTerm_eq (proofExchange m c f child witness)
  have rightSubstitution : Term.subst sigma
      (proofHeightDefinition.equation heightExchangeConstructor).right =
      labelSucc (proofHeightCall child) := by
    simp only [proofHeightDefinition, proofHeightExchangeEquation,
      proofHeightExchangeRight]
    unfold labelSucc proofHeightCall
    simp only [Term.subst]
    congr 1
    funext index
    refine Fin.cases ?_ (fun impossible => nomatch impossible) index
    change Term.subst sigma
      (Term.apply (signature := signature) (Fn.op .proofHeight)
        (at1 (.var (Var.inPrefix
          (V := proofHeightDefinition.plan.parameterSorts)
          (description.grammar.fields heightExchangeConstructor)
          (Fin.mk 3 (by decide)))))) = proofHeightCall child
    unfold proofHeightCall
    simp only [Term.subst]
    congr 1
    funext childIndex
    refine Fin.cases ?_ (fun impossible => nomatch impossible) childIndex
    change Term.subst sigma
      (.var (Var.inPrefix (V := proofHeightDefinition.plan.parameterSorts)
        (description.grammar.fields heightExchangeConstructor)
        (Fin.mk 3 (by decide)))) = child
    exact instanceSub_inPrefix (definition := proofHeightDefinition)
      heightExchangeConstructor fieldTerms parameters (Fin.mk 3 (by decide))
  rw [leftSubstitution, rightSubstitution] at raw
  exact raw

theorem proofHeightTensor_equation {mode : RMode} {V : List SortCode}
    {H : List (Form signature V)}
    (m : Expr V .mode) (c : Expr V .context) (f : Expr V .formula)
    (left right : Expr V .proof) :
    JointDerives proofCheckerFamily mode H
      (.eq (proofHeightCall (proofTensorRight m c f left right))
        (labelSucc (labelMaxCall (proofHeightCall left)
          (proofHeightCall right)))) := by
  let fieldTerms := heightTensorFields m c f left right
  let parameters := noHeightParameters (V := V)
  have raw := JointDerives.equationInstance (family := proofCheckerFamily)
    (mode := mode) (H := H) (V := V) heightTensorIndex
    heightTensorConstructor fieldTerms parameters
  change JointDerives proofCheckerFamily mode H
    ((entryAt heightTensorIndex).definition.equationInstance
      heightTensorConstructor fieldTerms parameters) at raw
  change JointDerives proofCheckerFamily mode H
    (proofHeightDefinition.equationInstance heightTensorConstructor
      fieldTerms parameters) at raw
  rw [FunctionDefinition.equationInstance_eq] at raw
  let sigma := proofHeightDefinition.instanceSub heightTensorConstructor
    fieldTerms parameters
  have recursiveSubstitution : Term.subst sigma
      (proofHeightDefinition.recursiveArgumentTerm heightTensorConstructor) =
      proofTensorRight m c f left right := by
    unfold FunctionDefinition.recursiveArgumentTerm
    change Term.subst sigma
        (cast (congrArg
          (Term signature (proofHeightDefinition.fieldScope heightTensorConstructor))
          (rfl : description.resultSort heightTensorConstructor.val = SortCode.proof))
          (Form.constructorTerm (V := proofHeightDefinition.plan.parameterSorts)
            description heightTensorConstructor.val)) =
      proofTensorRight m c f left right
    rw [Term.subst_cast]
    case same => exact heightTensorConstructor.property
    simp only [Form.constructorTerm, Term.subst]
    have sortEq : signature.functionResult
        (description.function heightTensorConstructor.val) =
        description.resultSort heightTensorConstructor.val := rfl
    rw [cast_eq (h := congrArg (Term signature V) sortEq)]
    congr 1
    funext index
    exact instanceSub_inPrefix (definition := proofHeightDefinition)
      heightTensorConstructor fieldTerms parameters index
  have leftSubstitution : Term.subst sigma
      (proofHeightDefinition.equationLeft heightTensorConstructor) =
      proofHeightCall (proofTensorRight m c f left right) := by
    unfold FunctionDefinition.equationLeft
    rw [ArgumentPlan.callTerm_subst]
    change proofHeightDefinition.plan.callTerm
      (Term.subst sigma
        (proofHeightDefinition.recursiveArgumentTerm heightTensorConstructor))
      (fun index => Term.subst sigma
        (proofHeightDefinition.parameterTerm heightTensorConstructor index)) = _
    rw [recursiveSubstitution]
    exact proofHeightPlan_callTerm_eq (proofTensorRight m c f left right)
  have rightSubstitution : Term.subst sigma
      (proofHeightDefinition.equation heightTensorConstructor).right =
      labelSucc (labelMaxCall (proofHeightCall left)
        (proofHeightCall right)) := by
    change Term.subst sigma proofHeightTensorRight =
      labelSucc (labelMaxCall (proofHeightCall left)
        (proofHeightCall right))
    change Term.subst sigma
      (labelSucc (labelMaxCall
        (proofHeightCall (.var (Var.inPrefix
          (V := proofHeightDefinition.plan.parameterSorts)
          (description.grammar.fields heightTensorConstructor)
          (Fin.mk 3 (by decide)))))
        (proofHeightCall (.var (Var.inPrefix
          (V := proofHeightDefinition.plan.parameterSorts)
          (description.grammar.fields heightTensorConstructor)
          (Fin.mk 4 (by decide))))))) =
      labelSucc (labelMaxCall (proofHeightCall left)
        (proofHeightCall right))
    rw [subst_labelSucc, subst_labelMaxCall]
    rw [subst_proofHeightCall, subst_proofHeightCall]
    congr 1
  rw [leftSubstitution, rightSubstitution] at raw
  exact raw

end Logic.Reasoning.Specification.Propositional.ProofCheck
