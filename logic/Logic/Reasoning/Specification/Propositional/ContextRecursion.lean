import Logic.Reasoning.Specification.Propositional.PermutationJoint

/-! Checked context append and length definitions over the same generated
context trees used by the permutation pass functions. -/

namespace Logic.Reasoning.Specification.Propositional.PermutationTheory

abbrev contextNilNode : grammar.ConstructorAt ctx :=
  { val := .original .contextNil, property := rfl }

abbrev contextConsNode : grammar.ConstructorAt ctx :=
  { val := .original .contextCons, property := rfl }

abbrev appendPlan :
    @ArgumentPlan Kind sig Fn.contextAppend ctx where
  parameterSorts := [ctx]
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := rfl
  role := fun index => if index.val = 1 then some 0 else none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have bound := index.isLt
    have lengthEq : (sig.functionArguments Fn.contextAppend).length = 2 := rfl
    by_cases one : index.val = 1
    case pos => simp [one] at selected
    case neg =>
      change index.val = 0
      omega
  role_sorted := by
    intro index parameter selected
    have parameterZero : parameter = (0 : Fin [ctx].length) := by
      apply Fin.ext
      have bound := parameter.isLt
      have lengthEq : [ctx].length = 1 := rfl
      omega
    subst parameter
    have one : index.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at selected
    simp [sig, fields, one]
  parameterArgument := fun _ => Fin.mk 1 (by decide)
  role_parameter := by
    intro parameter
    have parameterZero : parameter = (0 : Fin [ctx].length) := by
      apply Fin.ext
      have bound := parameter.isLt
      have lengthEq : [ctx].length = 1 := rfl
      omega
    subst parameter
    rfl
  role_injective := by
    intro left right parameter leftRole rightRole
    have parameterZero : parameter = (0 : Fin [ctx].length) := by
      apply Fin.ext
      have bound := parameter.isLt
      have lengthEq : [ctx].length = 1 := rfl
      omega
    subst parameter
    have leftOne : left.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at leftRole
    have rightOne : right.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at rightRole
    apply Fin.ext
    simp [leftOne, rightOne]

abbrev lengthPlan :
    @ArgumentPlan Kind sig Fn.contextLength ctx where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by decide)
  recursive_sort := rfl
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have bound := index.isLt
    have lengthEq : (sig.functionArguments Fn.contextLength).length = 1 := rfl
    omega
  role_sorted := by
    intro index parameter selected
    exact Fin.elim0 parameter
  parameterArgument := fun parameter => Fin.elim0 parameter
  role_parameter := fun parameter => Fin.elim0 parameter
  role_injective := by
    intro left right parameter leftRole rightRole
    exact Fin.elim0 parameter

abbrev appendNilScope : List Kind :=
  grammar.grammar.fields contextNilNode ++ appendPlan.parameterSorts

abbrev appendNilParameter : Var appendNilScope ctx :=
  Var.under (grammar.grammar.fields contextNilNode)
    (Var.indexed appendPlan.parameterSorts 0)

def appendNilEquation :
    Equation grammar Fn.contextAppend ctx appendPlan contextNilNode where
  right := Term.var appendNilParameter

abbrev appendConsScope : List Kind :=
  grammar.grammar.fields contextConsNode ++ appendPlan.parameterSorts

abbrev appendConsHeadEntry : Var appendConsScope item :=
  Var.inPrefix (V := appendPlan.parameterSorts)
    (grammar.grammar.fields contextConsNode) (Fin.mk 0 (by decide))

abbrev appendConsTailEntry : Var appendConsScope ctx :=
  Var.inPrefix (V := appendPlan.parameterSorts)
    (grammar.grammar.fields contextConsNode) (Fin.mk 1 (by decide))

abbrev appendConsParameterEntry : Var appendConsScope ctx :=
  Var.under (grammar.grammar.fields contextConsNode)
    (Var.indexed appendPlan.parameterSorts 0)

abbrev appendConsHead : Term sig appendConsScope item :=
  .var appendConsHeadEntry

abbrev appendConsTail : Term sig appendConsScope ctx :=
  .var appendConsTailEntry

abbrev appendConsParameter : Term sig appendConsScope ctx :=
  .var appendConsParameterEntry

abbrev appendConsSelfArguments :
    (index : Fin (sig.functionArguments Fn.contextAppend).length) ->
      Term sig appendConsScope (sig.functionArguments Fn.contextAppend)[index]
  | Fin.mk 0 _ => appendConsTail
  | Fin.mk 1 _ => appendConsParameter

abbrev appendConsSelf : Term sig appendConsScope ctx :=
  Term.apply (signature := sig) (V := appendConsScope)
    Fn.contextAppend appendConsSelfArguments

abbrev appendConsOuterArguments :
    (index : Fin (sig.functionArguments
      (Fn.inl (.original .contextCons))).length) ->
      Term sig appendConsScope
        (sig.functionArguments (Fn.inl (.original .contextCons)))[index]
  | Fin.mk 0 _ => appendConsHead
  | Fin.mk 1 _ => appendConsSelf

def appendConsEquation :
    Equation grammar Fn.contextAppend ctx appendPlan contextConsNode where
  right := Term.apply (signature := sig) (V := appendConsScope)
    (Fn.inl (.original .contextCons)) appendConsOuterArguments

abbrev appendDefinition : FunctionDefinition grammar where
  function := Fn.contextAppend
  recursiveSort := ctx
  plan := appendPlan
  equation
    | Subtype.mk (.original .contextNil) _ => appendNilEquation
    | Subtype.mk (.original .contextCons) _ => appendConsEquation

theorem contextCons_ne_append :
    (Fn.inl (.original .contextCons) = appendDefinition.function) -> False := by
  intro equal
  cases equal

abbrev appendFirstArgument :
    Fin (sig.functionArguments Fn.contextAppend).length :=
  Fin.mk 0 (by decide)

abbrev appendSecondArgument :
    Fin (sig.functionArguments Fn.contextAppend).length :=
  Fin.mk 1 (by decide)

abbrev appendConsSelfArgumentStrict :
    forall index, appendDefinition.StrictBody
      (constructor := contextConsNode)
      (appendConsSelfArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero =>
          exact FunctionDefinition.StrictBody.var
            (definition := appendDefinition)
            (constructor := contextConsNode) appendConsTailEntry
      | succ older =>
          cases older with
          | zero =>
              exact FunctionDefinition.StrictBody.var
                (definition := appendDefinition)
                (constructor := contextConsNode) appendConsParameterEntry
          | succ impossible =>
              simp at bound
              omega

abbrev appendConsSelfTailStrict :
    appendDefinition.StrictBody (constructor := contextConsNode)
      (appendConsSelfArguments appendFirstArgument) :=
  FunctionDefinition.StrictBody.var
    (definition := appendDefinition)
    (constructor := contextConsNode) appendConsTailEntry

abbrev appendConsSelfStrict :
    appendDefinition.StrictBody (constructor := contextConsNode)
      appendConsSelf := by
  apply FunctionDefinition.StrictBody.self
  exact appendConsSelfArgumentStrict
  exact {
    index := Fin.mk 1 (by decide)
    sameSort := rfl
    term_eq := by
      simp [appendConsSelfArguments, appendConsTail, appendConsTailEntry,
        appendDefinition, appendPlan]
  }

abbrev appendConsOuterArgumentStrict :
    forall index, appendDefinition.StrictBody
      (constructor := contextConsNode)
      (appendConsOuterArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero =>
          exact FunctionDefinition.StrictBody.var
            (definition := appendDefinition)
            (constructor := contextConsNode) appendConsHeadEntry
      | succ older =>
          cases older with
          | zero => exact appendConsSelfStrict
          | succ impossible =>
              simp at bound
              omega

abbrev appendStrict : appendDefinition.StrictDefinition where
  strict
    | Subtype.mk (.original .contextNil) _ =>
        FunctionDefinition.StrictBody.var
          (definition := appendDefinition)
          (constructor := contextNilNode) appendNilParameter
    | Subtype.mk (.original .contextCons) _ => by
        apply FunctionDefinition.StrictBody.other contextCons_ne_append
        exact appendConsOuterArgumentStrict

abbrev appendConsSelfArgumentOrdered :
    forall index, FunctionDefinition.HelperOrdered rank
      appendDefinition.function (appendConsSelfArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero => exact .var appendConsTailEntry
      | succ older =>
          cases older with
          | zero => exact .var appendConsParameterEntry
          | succ impossible =>
              simp at bound
              omega

abbrev appendConsSelfOrdered :
    FunctionDefinition.HelperOrdered rank appendDefinition.function
      appendConsSelf :=
  .self (sort := ctx) appendConsSelfArguments
    appendConsSelfArgumentOrdered

abbrev appendConsOuterArgumentOrdered :
    forall index, FunctionDefinition.HelperOrdered rank
      appendDefinition.function (appendConsOuterArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero => exact .var appendConsHeadEntry
      | succ older =>
          cases older with
          | zero => exact appendConsSelfOrdered
          | succ impossible =>
              simp at bound
              omega

abbrev appendChecked : CheckedDefinition rank appendDefinition where
  strict := appendStrict
  ordered
    | Subtype.mk (.original .contextNil) _ =>
        FunctionDefinition.HelperOrdered.var appendNilParameter
    | Subtype.mk (.original .contextCons) _ =>
        FunctionDefinition.HelperOrdered.other
          (sort := ctx) contextCons_ne_append (by decide)
          appendConsOuterArguments appendConsOuterArgumentOrdered

def labelZeroTerm (V : List Kind) : Expr V (Kind.data .label) :=
  Term.apply (signature := sig) (V := V)
    (Fn.inl (.original .labelZero)) (fun index => nomatch index)

def labelSuccTerm {V : List Kind}
    (previous : Expr V (Kind.data .label)) : Expr V (Kind.data .label) :=
  Term.apply (signature := sig) (V := V)
    (Fn.inl (.original .labelSucc)) (fun | Fin.mk 0 _ => previous)

def lengthCall {V : List Kind} (context : Expr V ctx) :
    Expr V (Kind.data .label) :=
  Term.apply (signature := sig) (V := V) Fn.contextLength
    (fun | Fin.mk 0 _ => context)

def lengthConsRecursiveArguments :
    (index : Fin (sig.functionArguments Fn.contextLength).length) ->
      Term sig [item, ctx]
        (sig.functionArguments Fn.contextLength)[index]
  | Fin.mk 0 _ => .var (Var.inPrefix (V := []) [item, ctx] 1)

def lengthConsSelf : Term sig [item, ctx] (Kind.data .label) :=
  lengthCall (.var (Var.inPrefix (V := []) [item, ctx] 1))

def lengthConsArguments :
    (index : Fin (sig.functionArguments
      (Fn.inl (.original .labelSucc))).length) ->
      Term sig [item, ctx]
        (sig.functionArguments (Fn.inl (.original .labelSucc)))[index]
  | Fin.mk 0 _ => lengthConsSelf

def lengthNilEquation :
    Equation grammar Fn.contextLength ctx lengthPlan contextNilNode where
  right := labelZeroTerm []

def lengthConsEquation :
    Equation grammar Fn.contextLength ctx lengthPlan contextConsNode where
  right := labelSuccTerm lengthConsSelf

abbrev lengthDefinition : FunctionDefinition grammar where
  function := Fn.contextLength
  recursiveSort := ctx
  plan := lengthPlan
  equation
    | Subtype.mk (.original .contextNil) _ => lengthNilEquation
    | Subtype.mk (.original .contextCons) _ => lengthConsEquation

theorem labelZero_ne_length :
    (Fn.inl (.original .labelZero) = lengthDefinition.function) -> False := by
  intro equal
  cases equal

theorem labelSucc_ne_length :
    (Fn.inl (.original .labelSucc) = lengthDefinition.function) -> False := by
  intro equal
  cases equal

abbrev lengthConsSelfStrict :
    lengthDefinition.StrictBody (constructor := contextConsNode)
      lengthConsSelf := by
  exact @FunctionDefinition.StrictBody.self Kind sig grammar
    lengthDefinition contextConsNode lengthConsRecursiveArguments
    (fun index => by
      cases index with
      | mk value bound =>
          cases value with
          | zero =>
              exact FunctionDefinition.StrictBody.var
                (definition := lengthDefinition)
                (constructor := contextConsNode)
                (Var.inPrefix (V := []) [item, ctx] 1)
          | succ impossible => simp at bound)
    {
      index := Fin.mk 1 (by decide)
      sameSort := rfl
      term_eq := rfl
    }

private abbrev lengthConsSelfOrdered :
    FunctionDefinition.HelperOrdered rank lengthDefinition.function
      lengthConsSelf := by
  apply FunctionDefinition.HelperOrdered.self (sort := ctx)
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero => exact .var (Var.inPrefix (V := []) [item, ctx] 1)
      | succ impossible => simp at bound

abbrev lengthConsArgumentsStrict :
    forall index, lengthDefinition.StrictBody
      (constructor := contextConsNode)
      (lengthConsArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero =>
          exact lengthConsSelfStrict
      | succ impossible =>
          simp at bound

private abbrev lengthConsArgumentsOrdered :
    forall index, FunctionDefinition.HelperOrdered rank lengthDefinition.function
      (lengthConsArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero =>
          exact lengthConsSelfOrdered
      | succ impossible =>
          simp at bound

abbrev lengthStrict : lengthDefinition.StrictDefinition where
  strict
    | Subtype.mk (.original .contextNil) _ => by
        change lengthDefinition.StrictBody (constructor := contextNilNode)
          lengthNilEquation.right
        exact FunctionDefinition.StrictBody.other
          (definition := lengthDefinition) (constructor := contextNilNode)
          (symbol := Fn.inl (.original .labelZero)) labelZero_ne_length
          (fun index => nomatch index) (fun index => nomatch index)
    | Subtype.mk (.original .contextCons) _ => by
        change lengthDefinition.StrictBody (constructor := contextConsNode)
          lengthConsEquation.right
        exact FunctionDefinition.StrictBody.other
          (definition := lengthDefinition) (constructor := contextConsNode)
          (symbol := Fn.inl (.original .labelSucc)) labelSucc_ne_length
          lengthConsArguments lengthConsArgumentsStrict

abbrev lengthChecked : CheckedDefinition rank lengthDefinition where
  strict := lengthStrict
  ordered
    | Subtype.mk (.original .contextNil) _ =>
        by
          change FunctionDefinition.HelperOrdered rank lengthDefinition.function
            lengthNilEquation.right
          exact FunctionDefinition.HelperOrdered.other
            (rank := rank) (bound := lengthDefinition.function)
            (symbol := Fn.inl (.original .labelZero))
            (sort := Kind.data .label) labelZero_ne_length (by decide)
            (fun index => nomatch index) (fun index => nomatch index)
    | Subtype.mk (.original .contextCons) _ =>
        by
          change FunctionDefinition.HelperOrdered rank lengthDefinition.function
            lengthConsEquation.right
          exact FunctionDefinition.HelperOrdered.other
            (rank := rank) (bound := lengthDefinition.function)
            (symbol := Fn.inl (.original .labelSucc))
            (sort := Kind.data .label) labelSucc_ne_length (by decide)
            lengthConsArguments lengthConsArgumentsOrdered

def oldFamilyIndex (index : Fin 10) (small : index.val < 8) :
    permutationFamily.Index :=
  Fin.mk index.val small

def oldFamilyToContext (index : permutationFamily.Index) : Fin 10 :=
  Fin.mk index.val (by
    have small : index.val < 8 := index.isLt
    omega)

def contextFamilyDefinition (index : Fin 10) : FunctionDefinition grammar :=
  if small : index.val < 8 then
    permutationFamily.definition (oldFamilyIndex index small)
  else if index.val = 8 then
    appendDefinition
  else
    lengthDefinition

theorem contextFamilyDefinition_old (index : permutationFamily.Index) :
    contextFamilyDefinition (oldFamilyToContext index) =
      permutationFamily.definition index := by
  unfold contextFamilyDefinition oldFamilyToContext oldFamilyIndex
  have small : index.val < 8 := index.isLt
  simp only [small, dite_true]

theorem contextAppend_disjoint (node : Node) :
    (Fn.contextAppend = Fn.inl node) -> False := by
  intro equal
  cases equal

theorem contextLength_disjoint (node : Node) :
    (Fn.contextLength = Fn.inl node) -> False := by
  intro equal
  cases equal

theorem entryFunction_ne_contextAppend (entry : FamilyEntry) :
    (entryFunction entry = Fn.contextAppend) -> False := by
  cases entry with
  | pass pass => cases pass <;> intro equal <;> cases equal
  | projection projection => cases projection <;> intro equal <;> cases equal

theorem entryFunction_ne_contextLength (entry : FamilyEntry) :
    (entryFunction entry = Fn.contextLength) -> False := by
  cases entry with
  | pass pass => cases pass <;> intro equal <;> cases equal
  | projection projection => cases projection <;> intro equal <;> cases equal

def contextFamily : DefinitionFamily grammar rank where
  size := 10
  definition := contextFamilyDefinition
  checked := by
    intro index
    unfold contextFamilyDefinition
    split
    next small => exact permutationFamily.checked (oldFamilyIndex index small)
    next large =>
      split
      next append => exact appendChecked
      next length => exact lengthChecked
  disjoint := by
    intro index constructor
    unfold contextFamilyDefinition
    split
    next small => exact permutationFamily.disjoint (oldFamilyIndex index small) constructor
    next large =>
      split
      next append => exact contextAppend_disjoint constructor
      next length => exact contextLength_disjoint constructor
  distinct := by
    intro left right sameFunction
    by_cases leftSmall : left.val < 8
    case pos =>
      have leftDefinition : contextFamilyDefinition left =
          permutationFamily.definition (oldFamilyIndex left leftSmall) := by
        simp [contextFamilyDefinition, leftSmall]
      by_cases rightSmall : right.val < 8
      case pos =>
        have rightDefinition : contextFamilyDefinition right =
            permutationFamily.definition (oldFamilyIndex right rightSmall) := by
          simp [contextFamilyDefinition, rightSmall]
        rw [leftDefinition, rightDefinition] at sameFunction
        have indices := permutationFamily.distinct sameFunction
        exact Fin.ext (by simpa [oldFamilyIndex] using congrArg Fin.val indices)
      case neg =>
        have rightCases : right.val = 8 \/ right.val = 9 := by omega
        cases rightCases with
        | inl rightValue =>
            have rightDefinition : contextFamilyDefinition right =
                appendDefinition := by
              simp [contextFamilyDefinition, rightValue]
            rw [leftDefinition, rightDefinition] at sameFunction
            apply False.elim
            exact entryFunction_ne_contextAppend _
              ((entryFunction_entryDefinition
                (entryOfIndex (oldFamilyIndex left leftSmall))).symm.trans
                  sameFunction)
        | inr rightValue =>
            have rightDefinition : contextFamilyDefinition right =
                lengthDefinition := by
              simp [contextFamilyDefinition, rightValue]
            rw [leftDefinition, rightDefinition] at sameFunction
            apply False.elim
            exact entryFunction_ne_contextLength _
              ((entryFunction_entryDefinition
                (entryOfIndex (oldFamilyIndex left leftSmall))).symm.trans
                  sameFunction)
    case neg =>
      have leftCases : left.val = 8 \/ left.val = 9 := by omega
      by_cases rightSmall : right.val < 8
      case pos =>
        have rightDefinition : contextFamilyDefinition right =
            permutationFamily.definition (oldFamilyIndex right rightSmall) := by
          simp [contextFamilyDefinition, rightSmall]
        cases leftCases with
        | inl leftValue =>
            have leftDefinition : contextFamilyDefinition left =
                appendDefinition := by
              simp [contextFamilyDefinition, leftValue]
            rw [leftDefinition, rightDefinition] at sameFunction
            apply False.elim
            exact entryFunction_ne_contextAppend _
              ((entryFunction_entryDefinition
                (entryOfIndex (oldFamilyIndex right rightSmall))).symm.trans
                  sameFunction.symm)
        | inr leftValue =>
            have leftDefinition : contextFamilyDefinition left =
                lengthDefinition := by
              simp [contextFamilyDefinition, leftValue]
            rw [leftDefinition, rightDefinition] at sameFunction
            apply False.elim
            exact entryFunction_ne_contextLength _
              ((entryFunction_entryDefinition
                (entryOfIndex (oldFamilyIndex right rightSmall))).symm.trans
                  sameFunction.symm)
      case neg =>
        have rightCases : right.val = 8 \/ right.val = 9 := by omega
        cases leftCases with
        | inl leftValue =>
            cases rightCases with
            | inl rightValue => apply Fin.ext; omega
            | inr rightValue =>
                exfalso
                have leftDefinition : contextFamilyDefinition left =
                    appendDefinition := by
                  simp [contextFamilyDefinition, leftValue]
                have rightDefinition : contextFamilyDefinition right =
                    lengthDefinition := by
                  simp [contextFamilyDefinition, rightValue]
                rw [leftDefinition, rightDefinition] at sameFunction
                have impossible : Fn.contextAppend = Fn.contextLength :=
                  sameFunction
                cases impossible
        | inr leftValue =>
            cases rightCases with
            | inl rightValue =>
                exfalso
                have leftDefinition : contextFamilyDefinition left =
                    lengthDefinition := by
                  simp [contextFamilyDefinition, leftValue]
                have rightDefinition : contextFamilyDefinition right =
                    appendDefinition := by
                  simp [contextFamilyDefinition, rightValue]
                rw [leftDefinition, rightDefinition] at sameFunction
                have impossible : Fn.contextLength = Fn.contextAppend :=
                  sameFunction
                cases impossible
            | inr rightValue => apply Fin.ext; omega

end Logic.Reasoning.Specification.Propositional.PermutationTheory
