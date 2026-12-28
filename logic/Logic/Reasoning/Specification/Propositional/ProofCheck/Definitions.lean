import Logic.Reasoning.Specification.Propositional.ProofCheck.Recursion

/-! Checked R12 definitions for the T04 local checker.  The definitions use
only generated-data recursion.  `labelMax` is also a checked definition.  Its
successor equation is `max (succ a) b = succ (max a (pred b))`, so recursion
remains structural in the first argument even though the second argument is
predecessor-adjusted. -/

namespace Logic.Reasoning.Specification.Propositional.ProofCheck

open Logic.Reasoning

@[simp] theorem at1_zero {P : Fin 1 -> Type} (value : P 0)
    (bound : 0 < 1) : at1 value (Fin.mk 0 bound) = value := rfl

@[simp] theorem at2_zero {P : Fin 2 -> Type} (left : P 0) (right : P 1)
    (bound : 0 < 2) : at2 left right (Fin.mk 0 bound) = left := rfl

@[simp] theorem at2_one {P : Fin 2 -> Type} (left : P 0) (right : P 1)
    (bound : 1 < 2) : at2 left right (Fin.mk 1 bound) = right := rfl

/-- One shared rank for all checked T04 definitions.  Constructors have rank
zero.  Comparison helpers are ordered by their own dependency layers, so no
two definitions can call one another. -/
def definitionRank : Fn -> Nat
  | .ctor _ => 0
  | .op .labelMax => 2
  | .op .modeEqual => 3
  | .op .labelEqual => 2
  | .op .formulaEqual => 3
  | .op .contextEqual => 4
  | .op .witnessCheck => 5
  | .op .proofCheck => 6
  | .op .proofHeight => 3
  | .op _ => 1

abbrev fieldTerm {params : List SortCode} (constructor : Constructor)
    (index : Fin (constructorFields constructor).length) :
    Term signature (constructorFields constructor ++ params)
      (constructorFields constructor)[index] :=
  .var (Var.inPrefix (V := params) (constructorFields constructor) index)

abbrev parameterTerm {params : List SortCode}
    (constructor : Constructor)
    (index : Fin params.length) :
    Term signature (constructorFields constructor ++ params) params[index] :=
  .var (Var.under (constructorFields constructor) (Var.indexed params index))

def strictLabelZero
    {definition : FunctionDefinition description}
    {constructor : description.ConstructorAt definition.recursiveSort}
    (different : (Fn.ctor .labelZero = definition.function) -> False) :
    definition.StrictBody (constructor := constructor)
      (Term.apply (signature := signature)
        (V := definition.fieldScope constructor)
        (Fn.ctor .labelZero) (fun index : Fin 0 => nomatch index)) :=
  FunctionDefinition.StrictBody.other
    (signature := signature) (definition := definition)
    (constructor := constructor)
    different
    (fun index : Fin 0 => nomatch index)
    (fun index : Fin 0 => nomatch index)

def strictFormulaZero
    {definition : FunctionDefinition description}
    {constructor : description.ConstructorAt definition.recursiveSort}
    (different : (Fn.ctor .formulaZero = definition.function) -> False) :
    definition.StrictBody (constructor := constructor)
      (Term.apply (signature := signature)
        (V := definition.fieldScope constructor)
        (Fn.ctor .formulaZero) (fun index : Fin 0 => nomatch index)) :=
  FunctionDefinition.StrictBody.other
    (signature := signature) (definition := definition)
    (constructor := constructor) different
    (fun index : Fin 0 => nomatch index)
    (fun index : Fin 0 => nomatch index)

def strictContextNil
    {definition : FunctionDefinition description}
    {constructor : description.ConstructorAt definition.recursiveSort}
    (different : (Fn.ctor .contextNil = definition.function) -> False) :
    definition.StrictBody (constructor := constructor)
      (Term.apply (signature := signature)
        (V := definition.fieldScope constructor)
        (Fn.ctor .contextNil) (fun index : Fin 0 => nomatch index)) :=
  FunctionDefinition.StrictBody.other
    (signature := signature) (definition := definition)
    (constructor := constructor) different
    (fun index : Fin 0 => nomatch index)
    (fun index : Fin 0 => nomatch index)

def strictLabelSucc
    {definition : FunctionDefinition description}
    {constructor : description.ConstructorAt definition.recursiveSort}
    (different : (Fn.ctor .labelSucc = definition.function) -> False)
    (argument : Term signature (definition.fieldScope constructor) .label)
    (argumentStrict : definition.StrictBody argument) :
    definition.StrictBody (constructor := constructor)
      (Term.apply (signature := signature)
        (V := definition.fieldScope constructor)
        (Fn.ctor .labelSucc) (at1 argument)) :=
  FunctionDefinition.StrictBody.other
    (signature := signature) (definition := definition)
    (constructor := constructor)
    different
    (at1 argument)
    (fun index => by
      match index with
      | Fin.mk value bound =>
          cases value with
          | zero => exact argumentStrict
          | succ value => simp [constructorFields] at bound)

theorem orderedLabelZero {V : List SortCode} {rank : Fn -> Nat}
    {bound : Fn} (different : (Fn.ctor .labelZero = bound) -> False)
    (decreases : rank (Fn.ctor .labelZero) < rank bound) :
    FunctionDefinition.HelperOrdered rank bound
      (Term.apply (signature := signature) (V := V)
        (Fn.ctor .labelZero) (fun index : Fin 0 => nomatch index)) :=
  FunctionDefinition.HelperOrdered.other (signature := signature)
    (sort := SortCode.label)
    different decreases
    (fun index : Fin 0 => nomatch index)
    (fun index : Fin 0 => nomatch index)

theorem orderedFormulaZero {V : List SortCode} {rank : Fn -> Nat}
    {bound : Fn} (different : (Fn.ctor .formulaZero = bound) -> False)
    (decreases : rank (Fn.ctor .formulaZero) < rank bound) :
    FunctionDefinition.HelperOrdered rank bound
      (Term.apply (signature := signature) (V := V)
        (Fn.ctor .formulaZero) (fun index : Fin 0 => nomatch index)) :=
  FunctionDefinition.HelperOrdered.other (signature := signature)
    (sort := SortCode.formula) different decreases
    (fun index : Fin 0 => nomatch index)
    (fun index : Fin 0 => nomatch index)

theorem orderedContextNil {V : List SortCode} {rank : Fn -> Nat}
    {bound : Fn} (different : (Fn.ctor .contextNil = bound) -> False)
    (decreases : rank (Fn.ctor .contextNil) < rank bound) :
    FunctionDefinition.HelperOrdered rank bound
      (Term.apply (signature := signature) (V := V)
        (Fn.ctor .contextNil) (fun index : Fin 0 => nomatch index)) :=
  FunctionDefinition.HelperOrdered.other (signature := signature)
    (sort := SortCode.context) different decreases
    (fun index : Fin 0 => nomatch index)
    (fun index : Fin 0 => nomatch index)

theorem orderedLabelSucc {rank : Fn -> Nat}
    {bound : Fn}
    {scope : List SortCode}
    (different : (Fn.ctor .labelSucc = bound) -> False)
    (decreases : rank (Fn.ctor .labelSucc) < rank bound)
    (argument : Term signature scope .label)
    (argumentOrdered : FunctionDefinition.HelperOrdered rank bound argument) :
    FunctionDefinition.HelperOrdered rank bound
      (Term.apply (signature := signature) (V := scope)
        (Fn.ctor .labelSucc) (at1 argument)) :=
  FunctionDefinition.HelperOrdered.other (signature := signature)
    (sort := SortCode.label)
    different decreases
    (at1 argument)
    (fun index => by
      match index with
      | Fin.mk value bound =>
          cases value with
          | zero => exact argumentOrdered
          | succ value => simp [constructorFields] at bound)

def labelCodeTerm {V : List SortCode} : Nat -> Term signature V .label
  | 0 => Term.apply (signature := signature) (V := V) (Fn.ctor .labelZero) at0
  | previous + 1 =>
      Term.apply (signature := signature) (V := V) (Fn.ctor .labelSucc)
        (at1 (labelCodeTerm previous))

def strictLabelCode
    {definition : FunctionDefinition description}
    {constructor : description.ConstructorAt definition.recursiveSort}
    (zeroDifferent : (Fn.ctor .labelZero = definition.function) -> False)
    (succDifferent : (Fn.ctor .labelSucc = definition.function) -> False)
    (code : Nat) :
    definition.StrictBody (constructor := constructor)
      (labelCodeTerm (V := definition.fieldScope constructor) code) :=
  match code with
  | 0 => strictLabelZero zeroDifferent
  | previous + 1 =>
      strictLabelSucc succDifferent (labelCodeTerm previous)
        (strictLabelCode zeroDifferent succDifferent previous)

theorem orderedLabelCode {V : List SortCode} {rank : Fn -> Nat}
    {bound : Fn}
    (zeroDifferent : (Fn.ctor .labelZero = bound) -> False)
    (zeroDecreases : rank (Fn.ctor .labelZero) < rank bound)
    (succDifferent : (Fn.ctor .labelSucc = bound) -> False)
    (succDecreases : rank (Fn.ctor .labelSucc) < rank bound)
    (code : Nat) :
    FunctionDefinition.HelperOrdered rank bound
      (labelCodeTerm (V := V) code) :=
  match code with
  | 0 => orderedLabelZero zeroDifferent zeroDecreases
  | previous + 1 =>
      orderedLabelSucc succDifferent succDecreases (labelCodeTerm previous)
        (orderedLabelCode zeroDifferent zeroDecreases succDifferent
          succDecreases previous)

/-! The boolean and unary-label helpers are deliberately total on generated
data.  They introduce no logic-specific trust beyond the checked equations. -/

abbrev verdictNotPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .verdictNot) SortCode.verdict := verdictNotPlan

abbrev verdictNotZeroScope : List SortCode :=
  constructorFields .verdictFalse ++ verdictNotPlanLocal.parameterSorts

abbrev verdictNotOneScope : List SortCode :=
  constructorFields .verdictTrue ++ verdictNotPlanLocal.parameterSorts

def verdictNotZeroEquation :
    Equation description (Fn.op .verdictNot) SortCode.verdict
      verdictNotPlanLocal (Subtype.mk .verdictFalse rfl) where
  right := Term.apply (signature := signature) (Fn.ctor .verdictTrue)
    (fun index => nomatch index)

def verdictNotOneEquation :
    Equation description (Fn.op .verdictNot) SortCode.verdict
      verdictNotPlanLocal (Subtype.mk .verdictTrue rfl) where
  right := Term.apply (signature := signature) (Fn.ctor .verdictFalse)
    (fun index => nomatch index)

def verdictNotDefinition : FunctionDefinition description where
  function := Fn.op .verdictNot
  recursiveSort := SortCode.verdict
  plan := verdictNotPlanLocal
  equation
    | (Subtype.mk .verdictFalse _) => verdictNotZeroEquation
    | (Subtype.mk .verdictTrue _) => verdictNotOneEquation

def verdictNotFalseStrict : verdictNotDefinition.StrictBody
    (constructor := (Subtype.mk .verdictFalse rfl)) verdictNotZeroEquation.right := by
  change verdictNotDefinition.StrictBody
    (Term.apply (signature := signature) (Fn.ctor .verdictTrue) _)
  apply FunctionDefinition.StrictBody.other
  next =>
    intro equal
    cases equal
  next =>
    intro index
    exact Fin.elim0 index

def verdictNotTrueStrict : verdictNotDefinition.StrictBody
    (constructor := (Subtype.mk .verdictTrue rfl)) verdictNotOneEquation.right := by
  change verdictNotDefinition.StrictBody
    (Term.apply (signature := signature) (Fn.ctor .verdictFalse) _)
  apply FunctionDefinition.StrictBody.other
  next =>
    intro equal
    cases equal
  next =>
    intro index
    exact Fin.elim0 index

def verdictNotStrict : verdictNotDefinition.StrictDefinition where
  strict
    | (Subtype.mk .verdictFalse _) => verdictNotFalseStrict
    | (Subtype.mk .verdictTrue _) => verdictNotTrueStrict

def verdictNotChecked : CheckedDefinition definitionRank verdictNotDefinition where
  strict := verdictNotStrict
  ordered
    | (Subtype.mk .verdictFalse _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .verdictNot)
          (Term.apply (signature := signature) (Fn.ctor .verdictTrue)
            (fun index => nomatch index))
        apply FunctionDefinition.HelperOrdered.other (sort := SortCode.verdict)
        next =>
          intro equal; cases equal
        next =>
          simp [definitionRank]
        next =>
          intro index; exact Fin.elim0 index
    | (Subtype.mk .verdictTrue _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .verdictNot)
          (Term.apply (signature := signature) (Fn.ctor .verdictFalse)
            (fun index => nomatch index))
        apply FunctionDefinition.HelperOrdered.other (sort := SortCode.verdict)
        next =>
          intro equal; cases equal
        next =>
          simp [definitionRank]
        next =>
          intro index; exact Fin.elim0 index

abbrev verdictAndPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .verdictAnd) SortCode.verdict := verdictAndPlan

def verdictAndFalseEquation :
    Equation description (Fn.op .verdictAnd) SortCode.verdict
      verdictAndPlanLocal (Subtype.mk .verdictFalse rfl) where
  right := Term.apply (signature := signature) (Fn.ctor .verdictFalse)
    (fun index => nomatch index)

def verdictAndTrueEquation :
    Equation description (Fn.op .verdictAnd) SortCode.verdict
      verdictAndPlanLocal (Subtype.mk .verdictTrue rfl) where
  right := parameterTerm (params := verdictAndPlanLocal.parameterSorts)
    .verdictTrue (Fin.mk 0 (by decide))

def verdictAndDefinition : FunctionDefinition description where
  function := Fn.op .verdictAnd
  recursiveSort := SortCode.verdict
  plan := verdictAndPlanLocal
  equation
    | (Subtype.mk .verdictFalse _) => verdictAndFalseEquation
    | (Subtype.mk .verdictTrue _) => verdictAndTrueEquation

def verdictAndFalseStrict : verdictAndDefinition.StrictBody
    (constructor := (Subtype.mk .verdictFalse rfl)) verdictAndFalseEquation.right := by
  change verdictAndDefinition.StrictBody
    (Term.apply (signature := signature) (Fn.ctor .verdictFalse)
      (fun index => nomatch index))
  apply FunctionDefinition.StrictBody.other
  next =>
    intro equal; cases equal
  next =>
    intro index; exact Fin.elim0 index

def verdictAndTrueStrict : verdictAndDefinition.StrictBody
    (constructor := (Subtype.mk .verdictTrue rfl)) verdictAndTrueEquation.right := by
  exact FunctionDefinition.StrictBody.var
    (definition := verdictAndDefinition)
    (constructor := (Subtype.mk .verdictTrue rfl))
    (Var.under (V := [SortCode.verdict]) []
      (Var.indexed [SortCode.verdict] (Fin.mk 0 (by decide))))

def verdictAndStrict : verdictAndDefinition.StrictDefinition where
  strict
    | (Subtype.mk .verdictFalse _) => verdictAndFalseStrict
    | (Subtype.mk .verdictTrue _) => verdictAndTrueStrict

def verdictAndChecked : CheckedDefinition definitionRank verdictAndDefinition where
  strict := verdictAndStrict
  ordered
    | (Subtype.mk .verdictFalse _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .verdictAnd)
          (Term.apply (signature := signature) (Fn.ctor .verdictFalse)
            (fun index => nomatch index))
        apply FunctionDefinition.HelperOrdered.other (sort := SortCode.verdict)
        next =>
          intro equal; cases equal
        next =>
          simp [definitionRank]
        next =>
          intro index; exact Fin.elim0 index
    | (Subtype.mk .verdictTrue _) => by
        exact FunctionDefinition.HelperOrdered.var
          (Var.under (V := [SortCode.verdict]) []
            (Var.indexed [SortCode.verdict] (Fin.mk 0 (by decide))))

abbrev labelIsZeroPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .labelIsZero) SortCode.label := labelIsZeroPlan

def labelIsZeroZeroEquation :
    Equation description (Fn.op .labelIsZero) SortCode.label
      labelIsZeroPlanLocal (Subtype.mk .labelZero rfl) where
  right := verdictTrue

def labelIsZeroSuccEquation :
    Equation description (Fn.op .labelIsZero) SortCode.label
      labelIsZeroPlanLocal (Subtype.mk .labelSucc rfl) where
  right := verdictFalse

def labelIsZeroDefinition : FunctionDefinition description where
  function := Fn.op .labelIsZero
  recursiveSort := SortCode.label
  plan := labelIsZeroPlanLocal
  equation
    | (Subtype.mk .labelZero _) => labelIsZeroZeroEquation
    | (Subtype.mk .labelSucc _) => labelIsZeroSuccEquation

def labelIsZeroZeroStrict : labelIsZeroDefinition.StrictBody
    (constructor := (Subtype.mk .labelZero rfl)) labelIsZeroZeroEquation.right := by
  change labelIsZeroDefinition.StrictBody verdictTrue
  apply FunctionDefinition.StrictBody.other
  next =>
    intro equal; cases equal
  next =>
    intro index; exact Fin.elim0 index

def labelIsZeroSuccStrict : labelIsZeroDefinition.StrictBody
    (constructor := (Subtype.mk .labelSucc rfl)) labelIsZeroSuccEquation.right := by
  change labelIsZeroDefinition.StrictBody verdictFalse
  apply FunctionDefinition.StrictBody.other
  next =>
    intro equal; cases equal
  next =>
    intro index; exact Fin.elim0 index

def labelIsZeroStrict : labelIsZeroDefinition.StrictDefinition where
  strict
    | (Subtype.mk .labelZero _) => labelIsZeroZeroStrict
    | (Subtype.mk .labelSucc _) => labelIsZeroSuccStrict

def labelIsZeroChecked : CheckedDefinition definitionRank labelIsZeroDefinition where
  strict := labelIsZeroStrict
  ordered
    | (Subtype.mk .labelZero _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .labelIsZero) verdictTrue
        apply FunctionDefinition.HelperOrdered.other (sort := SortCode.verdict)
        next =>
          intro equal; cases equal
        next =>
          simp [definitionRank]
        next =>
          intro index; exact Fin.elim0 index
    | (Subtype.mk .labelSucc _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .labelIsZero) verdictFalse
        apply FunctionDefinition.HelperOrdered.other (sort := SortCode.verdict)
        next =>
          intro equal; cases equal
        next =>
          simp [definitionRank]
        next =>
          intro index; exact Fin.elim0 index

abbrev labelPredPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .labelPred) SortCode.label := labelPredPlan

def labelPredZeroEquation :
    Equation description (Fn.op .labelPred) SortCode.label
      labelPredPlanLocal (Subtype.mk .labelZero rfl) where
  right := labelZero

def labelPredSuccEquation :
    Equation description (Fn.op .labelPred) SortCode.label
      labelPredPlanLocal (Subtype.mk .labelSucc rfl) where
  right := fieldTerm (params := []) .labelSucc (Fin.mk 0 (by decide))

def labelPredDefinition : FunctionDefinition description where
  function := Fn.op .labelPred
  recursiveSort := SortCode.label
  plan := labelPredPlanLocal
  equation
    | (Subtype.mk .labelZero _) => labelPredZeroEquation
    | (Subtype.mk .labelSucc _) => labelPredSuccEquation

def labelPredZeroStrict : labelPredDefinition.StrictBody
    (constructor := (Subtype.mk .labelZero rfl)) labelPredZeroEquation.right := by
  change labelPredDefinition.StrictBody labelZero
  apply FunctionDefinition.StrictBody.other
  next =>
    intro equal; cases equal
  next =>
    intro index; exact Fin.elim0 index

def labelPredSuccStrict : labelPredDefinition.StrictBody
    (constructor := (Subtype.mk .labelSucc rfl)) labelPredSuccEquation.right := by
  exact FunctionDefinition.StrictBody.var _

def labelPredStrict : labelPredDefinition.StrictDefinition where
  strict
    | (Subtype.mk .labelZero _) => labelPredZeroStrict
    | (Subtype.mk .labelSucc _) => labelPredSuccStrict

def labelPredChecked : CheckedDefinition definitionRank labelPredDefinition where
  strict := labelPredStrict
  ordered
    | (Subtype.mk .labelZero _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .labelPred) labelZero
        apply FunctionDefinition.HelperOrdered.other (sort := SortCode.label)
        next =>
          intro equal; cases equal
        next =>
          simp [definitionRank]
        next =>
          intro index; exact Fin.elim0 index
    | (Subtype.mk .labelSucc _) => by
        exact FunctionDefinition.HelperOrdered.var _

abbrev labelAddPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .labelAdd) SortCode.label := labelAddPlan

abbrev labelAddSuccScope : List SortCode :=
  constructorFields .labelSucc ++ labelAddPlanLocal.parameterSorts

abbrev labelAddSuccPrevious : Term signature labelAddSuccScope .label :=
  fieldTerm (params := labelAddPlanLocal.parameterSorts) .labelSucc
    (Fin.mk 0 (by decide))

abbrev labelAddSuccParameter : Term signature labelAddSuccScope .label :=
  parameterTerm (params := labelAddPlanLocal.parameterSorts) .labelSucc
    (Fin.mk 0 (by decide))

abbrev labelAddSuccArguments :
    (index : Fin (signature.functionArguments (Fn.op .labelAdd)).length) ->
      Term signature labelAddSuccScope
        (signature.functionArguments (Fn.op .labelAdd))[index]
  := at2 labelAddSuccPrevious labelAddSuccParameter

abbrev labelAddSuccSelf : Term signature labelAddSuccScope .label :=
  Term.apply (signature := signature) (Fn.op .labelAdd) labelAddSuccArguments

abbrev labelAddSuccOuterArguments :
    (index : Fin (signature.functionArguments (Fn.ctor .labelSucc)).length) ->
      Term signature labelAddSuccScope
        (signature.functionArguments (Fn.ctor .labelSucc))[index]
  := at1 labelAddSuccSelf

abbrev labelAddSuccRight : Term signature labelAddSuccScope .label :=
  Term.apply (signature := signature) (Fn.ctor .labelSucc)
    labelAddSuccOuterArguments

def labelAddZeroEquation :
    Equation description (Fn.op .labelAdd) SortCode.label
      labelAddPlanLocal (Subtype.mk .labelZero rfl) where
  right := parameterTerm (params := [SortCode.label]) .labelZero
    (Fin.mk 0 (by decide))

def labelAddSuccEquation :
    Equation description (Fn.op .labelAdd) SortCode.label
      labelAddPlanLocal (Subtype.mk .labelSucc rfl) where
  right := labelAddSuccRight

def labelAddDefinition : FunctionDefinition description where
  function := Fn.op .labelAdd
  recursiveSort := SortCode.label
  plan := labelAddPlanLocal
  equation
    | (Subtype.mk .labelZero _) => labelAddZeroEquation
    | (Subtype.mk .labelSucc _) => labelAddSuccEquation

def labelAddZeroStrict : labelAddDefinition.StrictBody
    (constructor := (Subtype.mk .labelZero rfl)) labelAddZeroEquation.right := by
  exact FunctionDefinition.StrictBody.var _

abbrev labelAddSuccArgumentsStrict :
    forall index, labelAddDefinition.StrictBody
      (constructor := (Subtype.mk .labelSucc rfl)) (labelAddSuccArguments index) := by
  intro callIndex
  match callIndex with
  | Fin.mk 0 _ => exact FunctionDefinition.StrictBody.var _
  | Fin.mk 1 _ => exact FunctionDefinition.StrictBody.var _

def labelAddSuccSelfStrict : labelAddDefinition.StrictBody
    (constructor := (Subtype.mk .labelSucc rfl)) labelAddSuccSelf :=
  FunctionDefinition.StrictBody.self
    (definition := labelAddDefinition)
    (constructor := (Subtype.mk .labelSucc rfl))
    (arguments := labelAddSuccArguments)
    labelAddSuccArgumentsStrict
    (recursiveChild := {
      index := Fin.mk 0 (by decide)
      sameSort := rfl
      term_eq := rfl
    })

def labelAddSuccStrict : labelAddDefinition.StrictBody
    (constructor := (Subtype.mk .labelSucc rfl)) labelAddSuccEquation.right := by
  change labelAddDefinition.StrictBody
    (constructor := (Subtype.mk .labelSucc rfl)) labelAddSuccRight
  unfold labelAddSuccRight
  unfold labelAddSuccOuterArguments
  exact strictLabelSucc (definition := labelAddDefinition)
    (constructor := (Subtype.mk .labelSucc rfl))
    (by intro equal; cases equal) labelAddSuccSelf labelAddSuccSelfStrict

abbrev labelAddSuccArgumentsOrdered :
    forall index, FunctionDefinition.HelperOrdered definitionRank
      labelAddDefinition.function (labelAddSuccArguments index) := by
  intro index
  match index with
  | Fin.mk 0 _ => exact FunctionDefinition.HelperOrdered.var _
  | Fin.mk 1 _ => exact FunctionDefinition.HelperOrdered.var _

def labelAddStrict : labelAddDefinition.StrictDefinition where
  strict
    | (Subtype.mk .labelZero _) => labelAddZeroStrict
    | (Subtype.mk .labelSucc _) => labelAddSuccStrict

theorem labelAddSuccOrdered :
    FunctionDefinition.HelperOrdered definitionRank labelAddDefinition.function
      labelAddSuccEquation.right := by
  change FunctionDefinition.HelperOrdered definitionRank
    (Fn.op .labelAdd) labelAddSuccRight
  unfold labelAddSuccRight
  unfold labelAddSuccOuterArguments
  exact orderedLabelSucc (by intro equal; cases equal)
    (by simp [definitionRank]) labelAddSuccSelf
    (FunctionDefinition.HelperOrdered.self (sort := SortCode.label)
      (arguments := labelAddSuccArguments) labelAddSuccArgumentsOrdered)

def labelAddChecked : CheckedDefinition definitionRank labelAddDefinition where
  strict := labelAddStrict
  ordered
    | (Subtype.mk .labelZero _) => by
        exact FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .labelSucc _) => labelAddSuccOrdered

abbrev modeTagPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .modeTag) SortCode.mode := modeTagPlan

abbrev modeTagFreeRight : Term signature
    (constructorFields .modeFree ++ modeTagPlanLocal.parameterSorts) .label :=
  Term.apply (signature := signature) (Fn.ctor .labelSucc)
    (at1 labelZero)

def modeTagFullEquation :
    Equation description (Fn.op .modeTag) SortCode.mode
      modeTagPlanLocal (Subtype.mk .modeFull rfl) where
  right := labelZero

def modeTagFreeEquation :
    Equation description (Fn.op .modeTag) SortCode.mode
      modeTagPlanLocal (Subtype.mk .modeFree rfl) where
  right := modeTagFreeRight

def modeTagDefinition : FunctionDefinition description where
  function := Fn.op .modeTag
  recursiveSort := SortCode.mode
  plan := modeTagPlanLocal
  equation
    | (Subtype.mk .modeFull _) => modeTagFullEquation
    | (Subtype.mk .modeFree _) => modeTagFreeEquation

def modeTagFullStrict : modeTagDefinition.StrictBody
    (constructor := (Subtype.mk .modeFull rfl)) modeTagFullEquation.right := by
  change modeTagDefinition.StrictBody labelZero
  apply FunctionDefinition.StrictBody.other
  next =>
    intro equal; cases equal
  next =>
    intro index; exact Fin.elim0 index

def modeTagFreeStrict : modeTagDefinition.StrictBody
    (constructor := (Subtype.mk .modeFree rfl)) modeTagFreeEquation.right := by
  change modeTagDefinition.StrictBody
    (constructor := (Subtype.mk .modeFree rfl)) modeTagFreeRight
  unfold modeTagFreeRight
  exact strictLabelSucc (by intro equal; cases equal) labelZero
    (strictLabelZero (by intro equal; cases equal)
      (definition := modeTagDefinition)
      (constructor := (Subtype.mk .modeFree rfl)))

def modeTagStrict : modeTagDefinition.StrictDefinition where
  strict
    | (Subtype.mk .modeFull _) => modeTagFullStrict
    | (Subtype.mk .modeFree _) => modeTagFreeStrict

theorem modeTagFreeOrdered :
    FunctionDefinition.HelperOrdered definitionRank modeTagDefinition.function
      modeTagFreeEquation.right := by
  change FunctionDefinition.HelperOrdered definitionRank
    (Fn.op .modeTag) modeTagFreeRight
  unfold modeTagFreeRight
  exact orderedLabelSucc (by intro equal; cases equal)
    (by simp [definitionRank]) labelZero
    (orderedLabelZero (by intro equal; cases equal)
      (by simp [definitionRank]))

def modeTagChecked : CheckedDefinition definitionRank modeTagDefinition where
  strict := modeTagStrict
  ordered
    | (Subtype.mk .modeFull _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .modeTag)
          (Term.apply (signature := signature) (Fn.ctor .labelZero)
            (fun index : Fin 0 => nomatch index))
        exact orderedLabelZero (by intro equal; cases equal)
          (by simp [definitionRank])
    | (Subtype.mk .modeFree _) => modeTagFreeOrdered

abbrev formulaTagPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .formulaTag) SortCode.formula := formulaTagPlan

def formulaTagEquation (constructor : description.ConstructorAt SortCode.formula)
    (code : Nat) : Equation description (Fn.op .formulaTag) SortCode.formula
      formulaTagPlanLocal constructor where
  right := labelCodeTerm (V := constructorFields constructor.val ++
    formulaTagPlanLocal.parameterSorts) code

def formulaTagCode : Constructor -> Nat
  | .formulaAtom => 0
  | .formulaOne => 1
  | .formulaTensor => 2
  | .formulaLolli => 3
  | .formulaConj => 4
  | .formulaPlus => 5
  | .formulaTop => 6
  | .formulaZero => 7
  | .formulaBang => 8
  | _ => 0

def formulaTagDefinition : FunctionDefinition description where
  function := Fn.op .formulaTag
  recursiveSort := SortCode.formula
  plan := formulaTagPlanLocal
  equation constructor := formulaTagEquation constructor (formulaTagCode constructor.val)

def formulaTagStrict : formulaTagDefinition.StrictDefinition where
  strict constructor :=
    strictLabelCode (definition := formulaTagDefinition) (constructor := constructor)
      (by intro equal; cases equal) (by intro equal; cases equal)
      (formulaTagCode constructor.val)

theorem formulaTagOrdered (constructor :
    description.ConstructorAt SortCode.formula) :
    FunctionDefinition.HelperOrdered definitionRank formulaTagDefinition.function
      (formulaTagDefinition.equation constructor).right := by
  exact orderedLabelCode (by intro equal; cases equal)
    (by simp [definitionRank, formulaTagDefinition])
    (by intro equal; cases equal)
    (by simp [definitionRank, formulaTagDefinition])
    (formulaTagCode constructor.val)

def formulaTagChecked : CheckedDefinition definitionRank formulaTagDefinition where
  strict := formulaTagStrict
  ordered := formulaTagOrdered

abbrev formulaDataPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .formulaData) SortCode.formula := formulaDataPlan

def formulaDataAtomEquation :
    Equation description (Fn.op .formulaData) SortCode.formula
      formulaDataPlanLocal (Subtype.mk .formulaAtom rfl) where
  right := fieldTerm (params := []) .formulaAtom (Fin.mk 0 (by decide))

def formulaDataOneEquation :
    Equation description (Fn.op .formulaData) SortCode.formula
      formulaDataPlanLocal (Subtype.mk .formulaOne rfl) where
  right := labelZero (V := description.grammar.fields (Subtype.mk .formulaOne rfl) ++ formulaDataPlanLocal.parameterSorts)

def formulaDataTensorEquation :
    Equation description (Fn.op .formulaData) SortCode.formula
      formulaDataPlanLocal (Subtype.mk .formulaTensor rfl) where
  right := labelZero (V := description.grammar.fields (Subtype.mk .formulaTensor rfl) ++ formulaDataPlanLocal.parameterSorts)

def formulaDataLolliEquation :
    Equation description (Fn.op .formulaData) SortCode.formula
      formulaDataPlanLocal (Subtype.mk .formulaLolli rfl) where
  right := labelZero (V := description.grammar.fields (Subtype.mk .formulaLolli rfl) ++ formulaDataPlanLocal.parameterSorts)

def formulaDataConjEquation :
    Equation description (Fn.op .formulaData) SortCode.formula
      formulaDataPlanLocal (Subtype.mk .formulaConj rfl) where
  right := labelZero (V := description.grammar.fields (Subtype.mk .formulaConj rfl) ++ formulaDataPlanLocal.parameterSorts)

def formulaDataPlusEquation :
    Equation description (Fn.op .formulaData) SortCode.formula
      formulaDataPlanLocal (Subtype.mk .formulaPlus rfl) where
  right := labelZero (V := description.grammar.fields (Subtype.mk .formulaPlus rfl) ++ formulaDataPlanLocal.parameterSorts)

def formulaDataTopEquation :
    Equation description (Fn.op .formulaData) SortCode.formula
      formulaDataPlanLocal (Subtype.mk .formulaTop rfl) where
  right := labelZero (V := description.grammar.fields (Subtype.mk .formulaTop rfl) ++ formulaDataPlanLocal.parameterSorts)

def formulaDataZeroEquation :
    Equation description (Fn.op .formulaData) SortCode.formula
      formulaDataPlanLocal (Subtype.mk .formulaZero rfl) where
  right := labelZero (V := description.grammar.fields (Subtype.mk .formulaZero rfl) ++ formulaDataPlanLocal.parameterSorts)

def formulaDataBangEquation :
    Equation description (Fn.op .formulaData) SortCode.formula
      formulaDataPlanLocal (Subtype.mk .formulaBang rfl) where
  right := labelZero

def formulaDataDefinition : FunctionDefinition description where
  function := Fn.op .formulaData
  recursiveSort := SortCode.formula
  plan := formulaDataPlanLocal
  equation
    | (Subtype.mk .formulaAtom _) => formulaDataAtomEquation
    | (Subtype.mk .formulaOne _) => formulaDataOneEquation
    | (Subtype.mk .formulaTensor _) => formulaDataTensorEquation
    | (Subtype.mk .formulaLolli _) => formulaDataLolliEquation
    | (Subtype.mk .formulaConj _) => formulaDataConjEquation
    | (Subtype.mk .formulaPlus _) => formulaDataPlusEquation
    | (Subtype.mk .formulaTop _) => formulaDataTopEquation
    | (Subtype.mk .formulaZero _) => formulaDataZeroEquation
    | (Subtype.mk .formulaBang _) => formulaDataBangEquation

def formulaDataStrict : formulaDataDefinition.StrictDefinition where
  strict
    | (Subtype.mk .formulaAtom _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .formulaOne _) => strictLabelZero (by intro equal; cases equal)
    | (Subtype.mk .formulaTensor _) => strictLabelZero (by intro equal; cases equal)
    | (Subtype.mk .formulaLolli _) => strictLabelZero (by intro equal; cases equal)
    | (Subtype.mk .formulaConj _) => strictLabelZero (by intro equal; cases equal)
    | (Subtype.mk .formulaPlus _) => strictLabelZero (by intro equal; cases equal)
    | (Subtype.mk .formulaTop _) => strictLabelZero (by intro equal; cases equal)
    | (Subtype.mk .formulaZero _) => strictLabelZero (by intro equal; cases equal)
    | (Subtype.mk .formulaBang _) => strictLabelZero (by intro equal; cases equal)

def formulaDataChecked : CheckedDefinition definitionRank formulaDataDefinition where
  strict := formulaDataStrict
  ordered
    | (Subtype.mk .formulaAtom _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .formulaOne _) => orderedLabelZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaDataDefinition])
    | (Subtype.mk .formulaTensor _) => orderedLabelZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaDataDefinition])
    | (Subtype.mk .formulaLolli _) => orderedLabelZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaDataDefinition])
    | (Subtype.mk .formulaConj _) => orderedLabelZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaDataDefinition])
    | (Subtype.mk .formulaPlus _) => orderedLabelZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaDataDefinition])
    | (Subtype.mk .formulaTop _) => orderedLabelZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaDataDefinition])
    | (Subtype.mk .formulaZero _) => orderedLabelZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaDataDefinition])
    | (Subtype.mk .formulaBang _) => orderedLabelZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaDataDefinition])

abbrev formulaLeftPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .formulaLeft) SortCode.formula := formulaLeftPlan

def formulaLeftAtomEquation :
    Equation description (Fn.op .formulaLeft) SortCode.formula
      formulaLeftPlanLocal (Subtype.mk .formulaAtom rfl) where
  right := formulaZero (V := description.grammar.fields (Subtype.mk .formulaAtom rfl) ++ formulaLeftPlanLocal.parameterSorts)

def formulaLeftOneEquation :
    Equation description (Fn.op .formulaLeft) SortCode.formula
      formulaLeftPlanLocal (Subtype.mk .formulaOne rfl) where
  right := formulaZero (V := description.grammar.fields (Subtype.mk .formulaOne rfl) ++ formulaLeftPlanLocal.parameterSorts)

def formulaLeftTensorEquation :
    Equation description (Fn.op .formulaLeft) SortCode.formula
      formulaLeftPlanLocal (Subtype.mk .formulaTensor rfl) where
  right := fieldTerm (params := []) .formulaTensor (Fin.mk 0 (by decide))

def formulaLeftLolliEquation :
    Equation description (Fn.op .formulaLeft) SortCode.formula
      formulaLeftPlanLocal (Subtype.mk .formulaLolli rfl) where
  right := fieldTerm (params := []) .formulaLolli (Fin.mk 0 (by decide))

def formulaLeftConjEquation :
    Equation description (Fn.op .formulaLeft) SortCode.formula
      formulaLeftPlanLocal (Subtype.mk .formulaConj rfl) where
  right := fieldTerm (params := []) .formulaConj (Fin.mk 0 (by decide))

def formulaLeftPlusEquation :
    Equation description (Fn.op .formulaLeft) SortCode.formula
      formulaLeftPlanLocal (Subtype.mk .formulaPlus rfl) where
  right := fieldTerm (params := []) .formulaPlus (Fin.mk 0 (by decide))

def formulaLeftTopEquation :
    Equation description (Fn.op .formulaLeft) SortCode.formula
      formulaLeftPlanLocal (Subtype.mk .formulaTop rfl) where
  right := formulaZero (V := description.grammar.fields (Subtype.mk .formulaTop rfl) ++ formulaLeftPlanLocal.parameterSorts)

def formulaLeftZeroEquation :
    Equation description (Fn.op .formulaLeft) SortCode.formula
      formulaLeftPlanLocal (Subtype.mk .formulaZero rfl) where
  right := formulaZero (V := description.grammar.fields (Subtype.mk .formulaZero rfl) ++ formulaLeftPlanLocal.parameterSorts)

def formulaLeftBangEquation :
    Equation description (Fn.op .formulaLeft) SortCode.formula
      formulaLeftPlanLocal (Subtype.mk .formulaBang rfl) where
  right := formulaZero (V := description.grammar.fields (Subtype.mk .formulaBang rfl) ++ formulaLeftPlanLocal.parameterSorts)

def formulaLeftDefinition : FunctionDefinition description where
  function := Fn.op .formulaLeft
  recursiveSort := SortCode.formula
  plan := formulaLeftPlanLocal
  equation
    | (Subtype.mk .formulaAtom _) => formulaLeftAtomEquation
    | (Subtype.mk .formulaOne _) => formulaLeftOneEquation
    | (Subtype.mk .formulaTensor _) => formulaLeftTensorEquation
    | (Subtype.mk .formulaLolli _) => formulaLeftLolliEquation
    | (Subtype.mk .formulaConj _) => formulaLeftConjEquation
    | (Subtype.mk .formulaPlus _) => formulaLeftPlusEquation
    | (Subtype.mk .formulaTop _) => formulaLeftTopEquation
    | (Subtype.mk .formulaZero _) => formulaLeftZeroEquation
    | (Subtype.mk .formulaBang _) => formulaLeftBangEquation

def formulaLeftStrict : formulaLeftDefinition.StrictDefinition where
  strict
    | (Subtype.mk .formulaAtom _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .formulaOne _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .formulaTensor _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .formulaLolli _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .formulaConj _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .formulaPlus _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .formulaTop _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .formulaZero _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .formulaBang _) => strictFormulaZero (by intro equal; cases equal)

def formulaLeftChecked : CheckedDefinition definitionRank formulaLeftDefinition where
  strict := formulaLeftStrict
  ordered
    | (Subtype.mk .formulaAtom _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaLeftDefinition])
    | (Subtype.mk .formulaOne _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaLeftDefinition])
    | (Subtype.mk .formulaTensor _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .formulaLolli _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .formulaConj _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .formulaPlus _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .formulaTop _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaLeftDefinition])
    | (Subtype.mk .formulaZero _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaLeftDefinition])
    | (Subtype.mk .formulaBang _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaLeftDefinition])

abbrev formulaRightPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .formulaRight) SortCode.formula := formulaRightPlan

def formulaRightAtomEquation :
    Equation description (Fn.op .formulaRight) SortCode.formula
      formulaRightPlanLocal (Subtype.mk .formulaAtom rfl) where
  right := formulaZero (V := description.grammar.fields (Subtype.mk .formulaAtom rfl) ++ formulaRightPlanLocal.parameterSorts)

def formulaRightOneEquation :
    Equation description (Fn.op .formulaRight) SortCode.formula
      formulaRightPlanLocal (Subtype.mk .formulaOne rfl) where
  right := formulaZero (V := description.grammar.fields (Subtype.mk .formulaOne rfl) ++ formulaRightPlanLocal.parameterSorts)

def formulaRightTensorEquation :
    Equation description (Fn.op .formulaRight) SortCode.formula
      formulaRightPlanLocal (Subtype.mk .formulaTensor rfl) where
  right := fieldTerm (params := []) .formulaTensor (Fin.mk 1 (by decide))

def formulaRightLolliEquation :
    Equation description (Fn.op .formulaRight) SortCode.formula
      formulaRightPlanLocal (Subtype.mk .formulaLolli rfl) where
  right := fieldTerm (params := []) .formulaLolli (Fin.mk 1 (by decide))

def formulaRightConjEquation :
    Equation description (Fn.op .formulaRight) SortCode.formula
      formulaRightPlanLocal (Subtype.mk .formulaConj rfl) where
  right := fieldTerm (params := []) .formulaConj (Fin.mk 1 (by decide))

def formulaRightPlusEquation :
    Equation description (Fn.op .formulaRight) SortCode.formula
      formulaRightPlanLocal (Subtype.mk .formulaPlus rfl) where
  right := fieldTerm (params := []) .formulaPlus (Fin.mk 1 (by decide))

def formulaRightTopEquation :
    Equation description (Fn.op .formulaRight) SortCode.formula
      formulaRightPlanLocal (Subtype.mk .formulaTop rfl) where
  right := formulaZero (V := description.grammar.fields (Subtype.mk .formulaTop rfl) ++ formulaRightPlanLocal.parameterSorts)

def formulaRightZeroEquation :
    Equation description (Fn.op .formulaRight) SortCode.formula
      formulaRightPlanLocal (Subtype.mk .formulaZero rfl) where
  right := formulaZero (V := description.grammar.fields (Subtype.mk .formulaZero rfl) ++ formulaRightPlanLocal.parameterSorts)

def formulaRightBangEquation :
    Equation description (Fn.op .formulaRight) SortCode.formula
      formulaRightPlanLocal (Subtype.mk .formulaBang rfl) where
  right := formulaZero (V := description.grammar.fields (Subtype.mk .formulaBang rfl) ++ formulaRightPlanLocal.parameterSorts)

def formulaRightDefinition : FunctionDefinition description where
  function := Fn.op .formulaRight
  recursiveSort := SortCode.formula
  plan := formulaRightPlanLocal
  equation
    | (Subtype.mk .formulaAtom _) => formulaRightAtomEquation
    | (Subtype.mk .formulaOne _) => formulaRightOneEquation
    | (Subtype.mk .formulaTensor _) => formulaRightTensorEquation
    | (Subtype.mk .formulaLolli _) => formulaRightLolliEquation
    | (Subtype.mk .formulaConj _) => formulaRightConjEquation
    | (Subtype.mk .formulaPlus _) => formulaRightPlusEquation
    | (Subtype.mk .formulaTop _) => formulaRightTopEquation
    | (Subtype.mk .formulaZero _) => formulaRightZeroEquation
    | (Subtype.mk .formulaBang _) => formulaRightBangEquation

def formulaRightStrict : formulaRightDefinition.StrictDefinition where
  strict
    | (Subtype.mk .formulaAtom _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .formulaOne _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .formulaTensor _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .formulaLolli _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .formulaConj _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .formulaPlus _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .formulaTop _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .formulaZero _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .formulaBang _) => strictFormulaZero (by intro equal; cases equal)

def formulaRightChecked : CheckedDefinition definitionRank formulaRightDefinition where
  strict := formulaRightStrict
  ordered
    | (Subtype.mk .formulaAtom _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaRightDefinition])
    | (Subtype.mk .formulaOne _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaRightDefinition])
    | (Subtype.mk .formulaTensor _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .formulaLolli _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .formulaConj _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .formulaPlus _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .formulaTop _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaRightDefinition])
    | (Subtype.mk .formulaZero _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaRightDefinition])
    | (Subtype.mk .formulaBang _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaRightDefinition])

abbrev contextHeadPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .contextHead) SortCode.context := contextHeadPlan

def contextHeadNilEquation :
    Equation description (Fn.op .contextHead) SortCode.context
      contextHeadPlanLocal (Subtype.mk .contextNil rfl) where
  right := formulaZero (V := description.grammar.fields (Subtype.mk .contextNil rfl) ++ contextHeadPlanLocal.parameterSorts)

def contextHeadConsEquation :
    Equation description (Fn.op .contextHead) SortCode.context
      contextHeadPlanLocal (Subtype.mk .contextCons rfl) where
  right := fieldTerm (params := []) .contextCons (Fin.mk 0 (by decide))

def contextHeadDefinition : FunctionDefinition description where
  function := Fn.op .contextHead
  recursiveSort := SortCode.context
  plan := contextHeadPlanLocal
  equation
    | (Subtype.mk .contextNil _) => contextHeadNilEquation
    | (Subtype.mk .contextCons _) => contextHeadConsEquation

def contextHeadStrict : contextHeadDefinition.StrictDefinition where
  strict
    | (Subtype.mk .contextNil _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .contextCons _) => FunctionDefinition.StrictBody.var _

def contextHeadChecked : CheckedDefinition definitionRank contextHeadDefinition where
  strict := contextHeadStrict
  ordered
    | (Subtype.mk .contextNil _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, contextHeadDefinition])
    | (Subtype.mk .contextCons _) => FunctionDefinition.HelperOrdered.var _

abbrev contextTailPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .contextTail) SortCode.context := contextTailPlan

def contextTailNilEquation :
    Equation description (Fn.op .contextTail) SortCode.context
      contextTailPlanLocal (Subtype.mk .contextNil rfl) where
  right := nil (V := description.grammar.fields (Subtype.mk .contextNil rfl) ++ contextTailPlanLocal.parameterSorts)

def contextTailConsEquation :
    Equation description (Fn.op .contextTail) SortCode.context
      contextTailPlanLocal (Subtype.mk .contextCons rfl) where
  right := fieldTerm (params := []) .contextCons (Fin.mk 1 (by decide))

def contextTailDefinition : FunctionDefinition description where
  function := Fn.op .contextTail
  recursiveSort := SortCode.context
  plan := contextTailPlanLocal
  equation
    | (Subtype.mk .contextNil _) => contextTailNilEquation
    | (Subtype.mk .contextCons _) => contextTailConsEquation

def contextTailStrict : contextTailDefinition.StrictDefinition where
  strict
    | (Subtype.mk .contextNil _) => strictContextNil (by intro equal; cases equal)
    | (Subtype.mk .contextCons _) => FunctionDefinition.StrictBody.var _

def contextTailChecked : CheckedDefinition definitionRank contextTailDefinition where
  strict := contextTailStrict
  ordered
    | (Subtype.mk .contextNil _) => orderedContextNil (by intro equal; cases equal)
        (by simp [definitionRank, contextTailDefinition])
    | (Subtype.mk .contextCons _) => FunctionDefinition.HelperOrdered.var _

abbrev proofModePlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .proofMode) SortCode.proof := proofModePlan

def proofModeIdentityEquation : Equation description (Fn.op .proofMode) SortCode.proof
      proofModePlanLocal (Subtype.mk .proofIdentity rfl) where
  right := fieldTerm (params := []) .proofIdentity (Fin.mk 0 (by decide))

def proofModeExchangeEquation : Equation description (Fn.op .proofMode) SortCode.proof
      proofModePlanLocal (Subtype.mk .proofExchange rfl) where
  right := fieldTerm (params := []) .proofExchange (Fin.mk 0 (by decide))

def proofModeTensorRightEquation : Equation description (Fn.op .proofMode) SortCode.proof
      proofModePlanLocal (Subtype.mk .proofTensorRight rfl) where
  right := fieldTerm (params := []) .proofTensorRight (Fin.mk 0 (by decide))

def proofModeMalformedEquation : Equation description (Fn.op .proofMode) SortCode.proof
      proofModePlanLocal (Subtype.mk .proofMalformed rfl) where
  right := fieldTerm (params := []) .proofMalformed (Fin.mk 0 (by decide))

def proofModeDefinition : FunctionDefinition description where
  function := Fn.op .proofMode
  recursiveSort := SortCode.proof
  plan := proofModePlanLocal
  equation
    | (Subtype.mk .proofIdentity _) => proofModeIdentityEquation
    | (Subtype.mk .proofExchange _) => proofModeExchangeEquation
    | (Subtype.mk .proofTensorRight _) => proofModeTensorRightEquation
    | (Subtype.mk .proofMalformed _) => proofModeMalformedEquation

def proofModeStrict : proofModeDefinition.StrictDefinition where
  strict
    | (Subtype.mk .proofIdentity _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .proofExchange _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .proofTensorRight _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .proofMalformed _) => FunctionDefinition.StrictBody.var _

def proofModeChecked : CheckedDefinition definitionRank proofModeDefinition where
  strict := proofModeStrict
  ordered
    | (Subtype.mk .proofIdentity _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .proofExchange _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .proofTensorRight _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .proofMalformed _) => FunctionDefinition.HelperOrdered.var _

abbrev proofContextPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .proofContext) SortCode.proof := proofContextPlan

def proofContextIdentityEquation : Equation description (Fn.op .proofContext) SortCode.proof
      proofContextPlanLocal (Subtype.mk .proofIdentity rfl) where
  right := fieldTerm (params := []) .proofIdentity (Fin.mk 1 (by decide))

def proofContextExchangeEquation : Equation description (Fn.op .proofContext) SortCode.proof
      proofContextPlanLocal (Subtype.mk .proofExchange rfl) where
  right := fieldTerm (params := []) .proofExchange (Fin.mk 1 (by decide))

def proofContextTensorRightEquation : Equation description (Fn.op .proofContext) SortCode.proof
      proofContextPlanLocal (Subtype.mk .proofTensorRight rfl) where
  right := fieldTerm (params := []) .proofTensorRight (Fin.mk 1 (by decide))

def proofContextMalformedEquation : Equation description (Fn.op .proofContext) SortCode.proof
      proofContextPlanLocal (Subtype.mk .proofMalformed rfl) where
  right := fieldTerm (params := []) .proofMalformed (Fin.mk 1 (by decide))

def proofContextDefinition : FunctionDefinition description where
  function := Fn.op .proofContext
  recursiveSort := SortCode.proof
  plan := proofContextPlanLocal
  equation
    | (Subtype.mk .proofIdentity _) => proofContextIdentityEquation
    | (Subtype.mk .proofExchange _) => proofContextExchangeEquation
    | (Subtype.mk .proofTensorRight _) => proofContextTensorRightEquation
    | (Subtype.mk .proofMalformed _) => proofContextMalformedEquation

def proofContextStrict : proofContextDefinition.StrictDefinition where
  strict
    | (Subtype.mk .proofIdentity _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .proofExchange _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .proofTensorRight _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .proofMalformed _) => FunctionDefinition.StrictBody.var _

def proofContextChecked : CheckedDefinition definitionRank proofContextDefinition where
  strict := proofContextStrict
  ordered
    | (Subtype.mk .proofIdentity _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .proofExchange _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .proofTensorRight _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .proofMalformed _) => FunctionDefinition.HelperOrdered.var _

abbrev proofFormulaPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .proofFormula) SortCode.proof := proofFormulaPlan

def proofFormulaIdentityEquation : Equation description (Fn.op .proofFormula) SortCode.proof
      proofFormulaPlanLocal (Subtype.mk .proofIdentity rfl) where
  right := fieldTerm (params := []) .proofIdentity (Fin.mk 2 (by decide))

def proofFormulaExchangeEquation : Equation description (Fn.op .proofFormula) SortCode.proof
      proofFormulaPlanLocal (Subtype.mk .proofExchange rfl) where
  right := fieldTerm (params := []) .proofExchange (Fin.mk 2 (by decide))

def proofFormulaTensorRightEquation : Equation description (Fn.op .proofFormula) SortCode.proof
      proofFormulaPlanLocal (Subtype.mk .proofTensorRight rfl) where
  right := fieldTerm (params := []) .proofTensorRight (Fin.mk 2 (by decide))

def proofFormulaMalformedEquation : Equation description (Fn.op .proofFormula) SortCode.proof
      proofFormulaPlanLocal (Subtype.mk .proofMalformed rfl) where
  right := fieldTerm (params := []) .proofMalformed (Fin.mk 2 (by decide))

def proofFormulaDefinition : FunctionDefinition description where
  function := Fn.op .proofFormula
  recursiveSort := SortCode.proof
  plan := proofFormulaPlanLocal
  equation
    | (Subtype.mk .proofIdentity _) => proofFormulaIdentityEquation
    | (Subtype.mk .proofExchange _) => proofFormulaExchangeEquation
    | (Subtype.mk .proofTensorRight _) => proofFormulaTensorRightEquation
    | (Subtype.mk .proofMalformed _) => proofFormulaMalformedEquation

def proofFormulaStrict : proofFormulaDefinition.StrictDefinition where
  strict
    | (Subtype.mk .proofIdentity _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .proofExchange _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .proofTensorRight _) => FunctionDefinition.StrictBody.var _
    | (Subtype.mk .proofMalformed _) => FunctionDefinition.StrictBody.var _

def proofFormulaChecked : CheckedDefinition definitionRank proofFormulaDefinition where
  strict := proofFormulaStrict
  ordered
    | (Subtype.mk .proofIdentity _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .proofExchange _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .proofTensorRight _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .proofMalformed _) => FunctionDefinition.HelperOrdered.var _

abbrev contextAppendPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .contextAppend) SortCode.context := contextAppendPlan

abbrev contextAppendNilScope : List SortCode :=
  constructorFields .contextNil ++ contextAppendPlanLocal.parameterSorts

abbrev contextAppendNilParameter : Term signature contextAppendNilScope .context :=
  parameterTerm (params := contextAppendPlanLocal.parameterSorts) .contextNil
    (Fin.mk 0 (by decide))

abbrev contextAppendConsScope : List SortCode :=
  constructorFields .contextCons ++ contextAppendPlanLocal.parameterSorts

abbrev contextAppendConsHead : Term signature contextAppendConsScope .formula :=
  fieldTerm (params := contextAppendPlanLocal.parameterSorts) .contextCons
    (Fin.mk 0 (by decide))

abbrev contextAppendConsTail : Term signature contextAppendConsScope .context :=
  fieldTerm (params := contextAppendPlanLocal.parameterSorts) .contextCons
    (Fin.mk 1 (by decide))

abbrev contextAppendConsParameter : Term signature contextAppendConsScope .context :=
  parameterTerm (params := contextAppendPlanLocal.parameterSorts) .contextCons
    (Fin.mk 0 (by decide))

abbrev contextAppendConsArguments :
    (index : Fin (signature.functionArguments (Fn.op .contextAppend)).length) ->
      Term signature contextAppendConsScope
        (signature.functionArguments (Fn.op .contextAppend))[index] :=
  at2 contextAppendConsTail contextAppendConsParameter

abbrev contextAppendConsSelf : Term signature contextAppendConsScope .context :=
  Term.apply (signature := signature) (Fn.op .contextAppend)
    contextAppendConsArguments

abbrev contextAppendConsOuterArguments :
    (index : Fin (signature.functionArguments (Fn.ctor .contextCons)).length) ->
      Term signature contextAppendConsScope
        (signature.functionArguments (Fn.ctor .contextCons))[index] :=
  at2 contextAppendConsHead contextAppendConsSelf

abbrev contextAppendConsRight : Term signature contextAppendConsScope .context :=
  Term.apply (signature := signature) (Fn.ctor .contextCons)
    contextAppendConsOuterArguments

def contextAppendNilEquation :
    Equation description (Fn.op .contextAppend) SortCode.context
      contextAppendPlanLocal (Subtype.mk .contextNil rfl) where
  right := contextAppendNilParameter

def contextAppendConsEquation :
    Equation description (Fn.op .contextAppend) SortCode.context
      contextAppendPlanLocal (Subtype.mk .contextCons rfl) where
  right := contextAppendConsRight

def contextAppendDefinition : FunctionDefinition description where
  function := Fn.op .contextAppend
  recursiveSort := SortCode.context
  plan := contextAppendPlanLocal
  equation
    | (Subtype.mk .contextNil _) => contextAppendNilEquation
    | (Subtype.mk .contextCons _) => contextAppendConsEquation

def contextAppendNilStrict : contextAppendDefinition.StrictBody
    (constructor := (Subtype.mk .contextNil rfl)) contextAppendNilEquation.right :=
  FunctionDefinition.StrictBody.var _

abbrev contextAppendConsArgumentsStrict :
    forall index, contextAppendDefinition.StrictBody
      (constructor := (Subtype.mk .contextCons rfl)) (contextAppendConsArguments index) := by
  intro index
  match index with
  | Fin.mk 0 _ => exact FunctionDefinition.StrictBody.var _
  | Fin.mk 1 _ => exact FunctionDefinition.StrictBody.var _

def contextAppendConsSelfStrict : contextAppendDefinition.StrictBody
    (constructor := (Subtype.mk .contextCons rfl)) contextAppendConsSelf :=
  FunctionDefinition.StrictBody.self
    (definition := contextAppendDefinition)
    (constructor := (Subtype.mk .contextCons rfl))
    contextAppendConsArguments contextAppendConsArgumentsStrict
    (recursiveChild := {
      index := Fin.mk 1 (by decide)
      sameSort := rfl
      term_eq := rfl
    })

def contextAppendConsStrict : contextAppendDefinition.StrictBody
    (constructor := (Subtype.mk .contextCons rfl)) contextAppendConsEquation.right := by
  change contextAppendDefinition.StrictBody
    (constructor := (Subtype.mk .contextCons rfl)) contextAppendConsRight
  unfold contextAppendConsRight contextAppendConsOuterArguments
  exact FunctionDefinition.StrictBody.other
    (definition := contextAppendDefinition)
    (constructor := (Subtype.mk .contextCons rfl))
    (symbol := Fn.ctor .contextCons)
    (by intro equal; cases equal)
    (at2 contextAppendConsHead contextAppendConsSelf)
    (by
      intro index
      match index with
      | Fin.mk 0 _ => exact FunctionDefinition.StrictBody.var _
      | Fin.mk 1 _ => exact contextAppendConsSelfStrict)

def contextAppendStrict : contextAppendDefinition.StrictDefinition where
  strict
    | (Subtype.mk .contextNil _) => contextAppendNilStrict
    | (Subtype.mk .contextCons _) => contextAppendConsStrict

abbrev contextAppendConsArgumentsOrdered :
    forall index, FunctionDefinition.HelperOrdered definitionRank
      contextAppendDefinition.function (contextAppendConsArguments index) := by
  intro index
  match index with
  | Fin.mk 0 _ => exact FunctionDefinition.HelperOrdered.var _
  | Fin.mk 1 _ => exact FunctionDefinition.HelperOrdered.var _

theorem contextAppendConsOrdered :
    FunctionDefinition.HelperOrdered definitionRank contextAppendDefinition.function
      contextAppendConsEquation.right := by
  change FunctionDefinition.HelperOrdered definitionRank
    (Fn.op .contextAppend) contextAppendConsRight
  unfold contextAppendConsRight contextAppendConsOuterArguments
  apply FunctionDefinition.HelperOrdered.other (sort := SortCode.context)
  next =>
    intro equal; cases equal
  next =>
    simp [definitionRank]
  next =>
    intro index
    match index with
    | Fin.mk 0 _ => exact FunctionDefinition.HelperOrdered.var _
    | Fin.mk 1 _ =>
        exact FunctionDefinition.HelperOrdered.self (sort := SortCode.context)
          contextAppendConsArguments contextAppendConsArgumentsOrdered

def contextAppendChecked : CheckedDefinition definitionRank contextAppendDefinition where
  strict := contextAppendStrict
  ordered
    | (Subtype.mk .contextNil _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .contextCons _) => contextAppendConsOrdered

abbrev verdictNotCall {V : List SortCode} (value : Term signature V .verdict) :
    Term signature V .verdict :=
  Term.apply (signature := signature) (Fn.op .verdictNot) (at1 value)

abbrev verdictAndCall {V : List SortCode}
    (left right : Term signature V .verdict) : Term signature V .verdict :=
  Term.apply (signature := signature) (Fn.op .verdictAnd) (at2 left right)

abbrev labelIsZeroCall {V : List SortCode} (value : Term signature V .label) :
    Term signature V .verdict :=
  Term.apply (signature := signature) (Fn.op .labelIsZero) (at1 value)

abbrev labelPredCall {V : List SortCode} (value : Term signature V .label) :
    Term signature V .label :=
  Term.apply (signature := signature) (Fn.op .labelPred) (at1 value)

abbrev labelEqualCall {V : List SortCode}
    (left right : Term signature V .label) : Term signature V .verdict :=
  Term.apply (signature := signature) (Fn.op .labelEqual) (at2 left right)

def strictLabelIsZeroCall
    {definition : FunctionDefinition description}
    {constructor : description.ConstructorAt definition.recursiveSort}
    (different : (Fn.op .labelIsZero = definition.function) -> False)
    (value : Term signature (definition.fieldScope constructor) .label)
    (valueStrict : definition.StrictBody value) :
    definition.StrictBody (constructor := constructor) (labelIsZeroCall value) := by
  unfold labelIsZeroCall
  exact FunctionDefinition.StrictBody.other
    (signature := signature) (definition := definition)
    (constructor := constructor) (symbol := Fn.op .labelIsZero)
    different (at1 value) (by
      intro index
      cases index with
      | mk number bound =>
          cases number with
          | zero =>
              change definition.StrictBody (constructor := constructor) value
              exact valueStrict
          | succ number => simp [operationFields] at bound)

def strictVerdictNotCall
    {definition : FunctionDefinition description}
    {constructor : description.ConstructorAt definition.recursiveSort}
    (different : (Fn.op .verdictNot = definition.function) -> False)
    (value : Term signature (definition.fieldScope constructor) .verdict)
    (valueStrict : definition.StrictBody value) :
    definition.StrictBody (constructor := constructor) (verdictNotCall value) := by
  unfold verdictNotCall
  exact FunctionDefinition.StrictBody.other
    (signature := signature) (definition := definition)
    (constructor := constructor) (symbol := Fn.op .verdictNot)
    different (at1 value) (by
      intro index
      cases index with
      | mk number bound =>
          cases number with
          | zero =>
              change definition.StrictBody (constructor := constructor) value
              exact valueStrict
          | succ number => simp [operationFields] at bound)

def strictLabelPredCall
    {definition : FunctionDefinition description}
    {constructor : description.ConstructorAt definition.recursiveSort}
    (different : (Fn.op .labelPred = definition.function) -> False)
    (value : Term signature (definition.fieldScope constructor) .label)
    (valueStrict : definition.StrictBody value) :
    definition.StrictBody (constructor := constructor) (labelPredCall value) := by
  unfold labelPredCall
  exact FunctionDefinition.StrictBody.other
    (signature := signature) (definition := definition)
    (constructor := constructor) (symbol := Fn.op .labelPred)
    different (at1 value) (by
      intro index
      cases index with
      | mk number bound =>
          cases number with
          | zero =>
              change definition.StrictBody (constructor := constructor) value
              exact valueStrict
          | succ number => simp [operationFields] at bound)

def strictVerdictAndCall
    {definition : FunctionDefinition description}
    {constructor : description.ConstructorAt definition.recursiveSort}
    (different : (Fn.op .verdictAnd = definition.function) -> False)
    (left right : Term signature (definition.fieldScope constructor) .verdict)
    (leftStrict : definition.StrictBody left)
    (rightStrict : definition.StrictBody right) :
    definition.StrictBody (constructor := constructor)
      (verdictAndCall left right) := by
  unfold verdictAndCall
  exact FunctionDefinition.StrictBody.other
    (signature := signature) (definition := definition)
    (constructor := constructor) (symbol := Fn.op .verdictAnd)
    different (at2 left right) (by
      intro index
      cases index with
      | mk number bound =>
          cases number with
          | zero =>
              change definition.StrictBody (constructor := constructor) left
              exact leftStrict
          | succ number =>
              cases number with
              | zero =>
                  change definition.StrictBody (constructor := constructor) right
                  exact rightStrict
              | succ number => simp [operationFields] at bound; omega)

theorem orderedLabelIsZeroCall
    {definition : FunctionDefinition description}
    (different : (Fn.op .labelIsZero = definition.function) -> False)
    (decreases : definitionRank (Fn.op .labelIsZero) <
      definitionRank definition.function)
    {V : List SortCode} (value : Term signature V .label)
    (valueOrdered : FunctionDefinition.HelperOrdered definitionRank
      definition.function value) :
    FunctionDefinition.HelperOrdered definitionRank definition.function
      (labelIsZeroCall value) := by
  unfold labelIsZeroCall
  apply FunctionDefinition.HelperOrdered.other
    (signature := signature) (sort := SortCode.verdict)
    different decreases
  next =>
    intro index
    cases index with
    | mk number bound =>
        cases number with
        | zero =>
            change FunctionDefinition.HelperOrdered definitionRank
              definition.function value
            exact valueOrdered
        | succ number => simp [operationFields] at bound

theorem orderedVerdictNotCall
    {definition : FunctionDefinition description}
    (different : (Fn.op .verdictNot = definition.function) -> False)
    (decreases : definitionRank (Fn.op .verdictNot) <
      definitionRank definition.function)
    {V : List SortCode} (value : Term signature V .verdict)
    (valueOrdered : FunctionDefinition.HelperOrdered definitionRank
      definition.function value) :
    FunctionDefinition.HelperOrdered definitionRank definition.function
      (verdictNotCall value) := by
  unfold verdictNotCall
  apply FunctionDefinition.HelperOrdered.other
    (signature := signature) (sort := SortCode.verdict)
    different decreases
  next =>
    intro index
    cases index with
    | mk number bound =>
        cases number with
        | zero =>
            change FunctionDefinition.HelperOrdered definitionRank
              definition.function value
            exact valueOrdered
        | succ number => simp [operationFields] at bound

theorem orderedLabelPredCall
    {definition : FunctionDefinition description}
    (different : (Fn.op .labelPred = definition.function) -> False)
    (decreases : definitionRank (Fn.op .labelPred) <
      definitionRank definition.function)
    {V : List SortCode} (value : Term signature V .label)
    (valueOrdered : FunctionDefinition.HelperOrdered definitionRank
      definition.function value) :
    FunctionDefinition.HelperOrdered definitionRank definition.function
      (labelPredCall value) := by
  unfold labelPredCall
  apply FunctionDefinition.HelperOrdered.other
    (signature := signature) (sort := SortCode.label)
    different decreases
  next =>
    intro index
    cases index with
    | mk number bound =>
        cases number with
        | zero =>
            change FunctionDefinition.HelperOrdered definitionRank
              definition.function value
            exact valueOrdered
        | succ number => simp [operationFields] at bound

abbrev labelMaxPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .labelMax) SortCode.label := labelMaxPlan

abbrev labelMaxSuccScope : List SortCode :=
  constructorFields .labelSucc ++ labelMaxPlanLocal.parameterSorts

abbrev labelMaxSuccPrevious : Term signature labelMaxSuccScope .label :=
  fieldTerm (params := labelMaxPlanLocal.parameterSorts) .labelSucc
    (Fin.mk 0 (by decide))

abbrev labelMaxSuccParameter : Term signature labelMaxSuccScope .label :=
  parameterTerm (params := labelMaxPlanLocal.parameterSorts) .labelSucc
    (Fin.mk 0 (by decide))

abbrev labelMaxSuccArguments :
    (index : Fin (signature.functionArguments (Fn.op .labelMax)).length) ->
      Term signature labelMaxSuccScope
        (signature.functionArguments (Fn.op .labelMax))[index] :=
  at2 labelMaxSuccPrevious (labelPredCall labelMaxSuccParameter)

abbrev labelMaxSuccSelf : Term signature labelMaxSuccScope .label :=
  Term.apply (signature := signature) (Fn.op .labelMax) labelMaxSuccArguments

abbrev labelMaxSuccRight : Term signature labelMaxSuccScope .label :=
  labelSucc labelMaxSuccSelf

def labelMaxZeroEquation :
    Equation description (Fn.op .labelMax) SortCode.label
      labelMaxPlanLocal (Subtype.mk .labelZero rfl) where
  right := parameterTerm (params := [SortCode.label]) .labelZero
    (Fin.mk 0 (by decide))

def labelMaxSuccEquation :
    Equation description (Fn.op .labelMax) SortCode.label
      labelMaxPlanLocal (Subtype.mk .labelSucc rfl) where
  right := labelMaxSuccRight

def labelMaxDefinition : FunctionDefinition description where
  function := Fn.op .labelMax
  recursiveSort := SortCode.label
  plan := labelMaxPlanLocal
  equation
    | (Subtype.mk .labelZero _) => labelMaxZeroEquation
    | (Subtype.mk .labelSucc _) => labelMaxSuccEquation

def labelMaxZeroStrict : labelMaxDefinition.StrictBody
    (constructor := (Subtype.mk .labelZero rfl)) labelMaxZeroEquation.right := by
  exact FunctionDefinition.StrictBody.var _

def labelMaxSuccArgumentsStrict :
    forall index, labelMaxDefinition.StrictBody
      (constructor := (Subtype.mk .labelSucc rfl)) (labelMaxSuccArguments index) := by
  intro callIndex
  match callIndex with
  | Fin.mk 0 _ => exact FunctionDefinition.StrictBody.var _
  | Fin.mk 1 _ =>
      exact strictLabelPredCall (definition := labelMaxDefinition)
        (constructor := (Subtype.mk .labelSucc rfl))
        (by intro equal; cases equal) labelMaxSuccParameter
        (FunctionDefinition.StrictBody.var _)

def labelMaxSuccSelfStrict : labelMaxDefinition.StrictBody
    (constructor := (Subtype.mk .labelSucc rfl)) labelMaxSuccSelf :=
  FunctionDefinition.StrictBody.self
    (definition := labelMaxDefinition)
    (constructor := (Subtype.mk .labelSucc rfl))
    (arguments := labelMaxSuccArguments)
    labelMaxSuccArgumentsStrict
    (recursiveChild := {
      index := Fin.mk 0 (by decide)
      sameSort := rfl
      term_eq := rfl
    })

def labelMaxSuccStrict : labelMaxDefinition.StrictBody
    (constructor := (Subtype.mk .labelSucc rfl)) labelMaxSuccEquation.right := by
  change labelMaxDefinition.StrictBody
    (constructor := (Subtype.mk .labelSucc rfl)) labelMaxSuccRight
  unfold labelMaxSuccRight
  exact strictLabelSucc (definition := labelMaxDefinition)
    (constructor := (Subtype.mk .labelSucc rfl))
    (by intro equal; cases equal) labelMaxSuccSelf labelMaxSuccSelfStrict

abbrev labelMaxSuccArgumentsOrdered :
    forall index, FunctionDefinition.HelperOrdered definitionRank
      labelMaxDefinition.function (labelMaxSuccArguments index) := by
  intro callIndex
  match callIndex with
  | Fin.mk 0 _ => exact FunctionDefinition.HelperOrdered.var _
  | Fin.mk 1 _ =>
      exact orderedLabelPredCall (definition := labelMaxDefinition)
        (by intro equal; cases equal) (by decide)
        labelMaxSuccParameter (FunctionDefinition.HelperOrdered.var _)

theorem labelMaxSuccOrdered :
    FunctionDefinition.HelperOrdered definitionRank labelMaxDefinition.function
      labelMaxSuccEquation.right := by
  change FunctionDefinition.HelperOrdered definitionRank
    (Fn.op .labelMax) labelMaxSuccRight
  unfold labelMaxSuccRight
  exact orderedLabelSucc (by intro equal; cases equal)
    (by simp [definitionRank]) labelMaxSuccSelf
    (FunctionDefinition.HelperOrdered.self (sort := SortCode.label)
      (arguments := labelMaxSuccArguments) labelMaxSuccArgumentsOrdered)

def labelMaxStrict : labelMaxDefinition.StrictDefinition where
  strict
    | (Subtype.mk .labelZero _) => labelMaxZeroStrict
    | (Subtype.mk .labelSucc _) => labelMaxSuccStrict

def labelMaxChecked : CheckedDefinition definitionRank labelMaxDefinition where
  strict := labelMaxStrict
  ordered
    | (Subtype.mk .labelZero _) => FunctionDefinition.HelperOrdered.var _
    | (Subtype.mk .labelSucc _) => labelMaxSuccOrdered

theorem orderedVerdictAndCall
    {definition : FunctionDefinition description}
    (different : (Fn.op .verdictAnd = definition.function) -> False)
    (decreases : definitionRank (Fn.op .verdictAnd) <
      definitionRank definition.function)
    {V : List SortCode} (left right : Term signature V .verdict)
    (leftOrdered : FunctionDefinition.HelperOrdered definitionRank
      definition.function left)
    (rightOrdered : FunctionDefinition.HelperOrdered definitionRank
      definition.function right) :
    FunctionDefinition.HelperOrdered definitionRank definition.function
      (verdictAndCall left right) := by
  unfold verdictAndCall
  apply FunctionDefinition.HelperOrdered.other
    (signature := signature) (sort := SortCode.verdict)
    different decreases
  next =>
    intro index
    cases index with
    | mk number bound =>
        cases number with
        | zero =>
            change FunctionDefinition.HelperOrdered definitionRank
              definition.function left
            exact leftOrdered
        | succ number =>
            cases number with
            | zero =>
                change FunctionDefinition.HelperOrdered definitionRank
                  definition.function right
                exact rightOrdered
            | succ number => simp [operationFields] at bound; omega

abbrev labelEqualPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .labelEqual) SortCode.label := labelEqualPlan

abbrev labelEqualSuccScope : List SortCode :=
  constructorFields .labelSucc ++ labelEqualPlanLocal.parameterSorts

abbrev labelEqualSuccPrevious : Term signature labelEqualSuccScope .label :=
  fieldTerm (params := labelEqualPlanLocal.parameterSorts) .labelSucc
    (Fin.mk 0 (by decide))

abbrev labelEqualSuccParameter : Term signature labelEqualSuccScope .label :=
  parameterTerm (params := labelEqualPlanLocal.parameterSorts) .labelSucc
    (Fin.mk 0 (by decide))

abbrev labelEqualZeroRight : Term signature
    (constructorFields .labelZero ++ labelEqualPlanLocal.parameterSorts) .verdict :=
  labelIsZeroCall (parameterTerm (params := labelEqualPlanLocal.parameterSorts)
    .labelZero (Fin.mk 0 (by decide)))

abbrev labelEqualSuccArguments :
    (index : Fin (signature.functionArguments (Fn.op .labelEqual)).length) ->
      Term signature labelEqualSuccScope
        (signature.functionArguments (Fn.op .labelEqual))[index] :=
  at2 labelEqualSuccPrevious (labelPredCall labelEqualSuccParameter)

abbrev labelEqualSuccRight : Term signature labelEqualSuccScope .verdict :=
  verdictAndCall (verdictNotCall (labelIsZeroCall labelEqualSuccParameter))
    (Term.apply (signature := signature) (Fn.op .labelEqual)
      labelEqualSuccArguments)

def labelEqualZeroEquation :
    Equation description (Fn.op .labelEqual) SortCode.label
      labelEqualPlanLocal (Subtype.mk .labelZero rfl) where
  right := labelEqualZeroRight

def labelEqualSuccEquation :
    Equation description (Fn.op .labelEqual) SortCode.label
      labelEqualPlanLocal (Subtype.mk .labelSucc rfl) where
  right := labelEqualSuccRight

def labelEqualDefinition : FunctionDefinition description where
  function := Fn.op .labelEqual
  recursiveSort := SortCode.label
  plan := labelEqualPlanLocal
  equation
    | (Subtype.mk .labelZero _) => labelEqualZeroEquation
    | (Subtype.mk .labelSucc _) => labelEqualSuccEquation

def labelEqualZeroStrict : labelEqualDefinition.StrictBody
    (constructor := (Subtype.mk .labelZero rfl)) labelEqualZeroEquation.right := by
  change labelEqualDefinition.StrictBody
    (constructor := (Subtype.mk .labelZero rfl)) labelEqualZeroRight
  exact strictLabelIsZeroCall (definition := labelEqualDefinition)
    (constructor := (Subtype.mk .labelZero rfl))
    (by intro equal; cases equal)
    (parameterTerm (params := labelEqualPlanLocal.parameterSorts)
      .labelZero (Fin.mk 0 (by decide)))
    (FunctionDefinition.StrictBody.var _)

abbrev labelEqualSuccRecursiveCall : Term signature labelEqualSuccScope .verdict :=
  Term.apply (signature := signature) (Fn.op .labelEqual) labelEqualSuccArguments

def labelEqualSuccRecursiveStrict : labelEqualDefinition.StrictBody
    (constructor := (Subtype.mk .labelSucc rfl)) labelEqualSuccRecursiveCall :=
  FunctionDefinition.StrictBody.self
    (definition := labelEqualDefinition)
    (constructor := (Subtype.mk .labelSucc rfl))
    (arguments := labelEqualSuccArguments)
    (argumentsStrict := by
      intro callIndex
      have lengthTwo : (signature.functionArguments (Fn.op .labelEqual)).length = 2 := rfl
      have bound : callIndex.val < 2 := Nat.lt_of_lt_of_eq callIndex.isLt lengthTwo
      by_cases zero : callIndex.val = 0
      next =>
        have same : callIndex = Fin.mk 0 (by decide) := Fin.ext zero
        subst callIndex
        change labelEqualDefinition.StrictBody
          (constructor := (Subtype.mk .labelSucc rfl)) labelEqualSuccPrevious
        exact FunctionDefinition.StrictBody.var _
      next =>
        have one : callIndex.val = 1 := by omega
        have same : callIndex = Fin.mk 1 (by decide) := Fin.ext one
        subst callIndex
        change labelEqualDefinition.StrictBody
          (constructor := (Subtype.mk .labelSucc rfl))
          (labelPredCall labelEqualSuccParameter)
        exact strictLabelPredCall (definition := labelEqualDefinition)
          (constructor := (Subtype.mk .labelSucc rfl))
          (by intro equal; cases equal) labelEqualSuccParameter
          (FunctionDefinition.StrictBody.var _))
    (recursiveChild := {
      index := Fin.mk 0 (by decide)
      sameSort := rfl
      term_eq := rfl
    })

def labelEqualSuccStrict : labelEqualDefinition.StrictBody
    (constructor := (Subtype.mk .labelSucc rfl)) labelEqualSuccEquation.right := by
  change labelEqualDefinition.StrictBody
    (constructor := (Subtype.mk .labelSucc rfl)) labelEqualSuccRight
  unfold labelEqualSuccRight
  exact strictVerdictAndCall (definition := labelEqualDefinition)
    (constructor := (Subtype.mk .labelSucc rfl))
    (by intro equal; cases equal)
    (verdictNotCall (labelIsZeroCall labelEqualSuccParameter))
    labelEqualSuccRecursiveCall
    (strictVerdictNotCall (definition := labelEqualDefinition)
      (constructor := (Subtype.mk .labelSucc rfl))
      (by intro equal; cases equal) (labelIsZeroCall labelEqualSuccParameter)
      (strictLabelIsZeroCall (definition := labelEqualDefinition)
        (constructor := (Subtype.mk .labelSucc rfl))
        (by intro equal; cases equal) labelEqualSuccParameter
        (FunctionDefinition.StrictBody.var _)))
    labelEqualSuccRecursiveStrict

def labelEqualStrict : labelEqualDefinition.StrictDefinition where
  strict
    | (Subtype.mk .labelZero _) => labelEqualZeroStrict
    | (Subtype.mk .labelSucc _) => labelEqualSuccStrict

theorem labelEqualSuccRecursiveOrdered :
    FunctionDefinition.HelperOrdered definitionRank labelEqualDefinition.function
      labelEqualSuccRecursiveCall := by
  apply FunctionDefinition.HelperOrdered.self (sort := SortCode.label)
    (arguments := labelEqualSuccArguments)
  intro callIndex
  have lengthTwo : (signature.functionArguments (Fn.op .labelEqual)).length = 2 := rfl
  have bound : callIndex.val < 2 := Nat.lt_of_lt_of_eq callIndex.isLt lengthTwo
  by_cases zero : callIndex.val = 0
  next =>
    have same : callIndex = Fin.mk 0 (by decide) := Fin.ext zero
    subst callIndex
    change FunctionDefinition.HelperOrdered definitionRank
      labelEqualDefinition.function labelEqualSuccPrevious
    exact FunctionDefinition.HelperOrdered.var _
  next =>
    have one : callIndex.val = 1 := by omega
    have same : callIndex = Fin.mk 1 (by decide) := Fin.ext one
    subst callIndex
    change FunctionDefinition.HelperOrdered definitionRank
      labelEqualDefinition.function
      (labelPredCall labelEqualSuccParameter)
    exact orderedLabelPredCall (definition := labelEqualDefinition)
      (by intro equal; cases equal)
      (by simp [definitionRank, labelEqualDefinition]) labelEqualSuccParameter
      (FunctionDefinition.HelperOrdered.var _)

def labelEqualChecked : CheckedDefinition definitionRank labelEqualDefinition where
  strict := labelEqualStrict
  ordered
    | (Subtype.mk .labelZero _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .labelEqual) labelEqualZeroRight
        exact orderedLabelIsZeroCall (definition := labelEqualDefinition)
          (by intro equal; cases equal)
          (by simp [definitionRank, labelEqualDefinition])
          (parameterTerm (params := labelEqualPlanLocal.parameterSorts)
            .labelZero (Fin.mk 0 (by decide)))
          (FunctionDefinition.HelperOrdered.var _)
    | (Subtype.mk .labelSucc _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .labelEqual) labelEqualSuccRight
        unfold labelEqualSuccRight
        exact orderedVerdictAndCall (definition := labelEqualDefinition)
          (by intro equal; cases equal)
          (by simp [definitionRank, labelEqualDefinition])
          (verdictNotCall (labelIsZeroCall labelEqualSuccParameter))
          labelEqualSuccRecursiveCall
          (orderedVerdictNotCall (definition := labelEqualDefinition)
            (by intro equal; cases equal)
            (by simp [definitionRank, labelEqualDefinition])
            (labelIsZeroCall labelEqualSuccParameter)
            (orderedLabelIsZeroCall (definition := labelEqualDefinition)
              (by intro equal; cases equal)
              (by simp [definitionRank, labelEqualDefinition])
              labelEqualSuccParameter (FunctionDefinition.HelperOrdered.var _)))
          labelEqualSuccRecursiveOrdered

abbrev formulaBodyPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .formulaBody) SortCode.formula := formulaBodyPlan

def formulaBodyAtomEquation :
    Equation description (Fn.op .formulaBody) SortCode.formula
      formulaBodyPlanLocal (Subtype.mk .formulaAtom rfl) where
  right := formulaZero

def formulaBodyOneEquation :
    Equation description (Fn.op .formulaBody) SortCode.formula
      formulaBodyPlanLocal (Subtype.mk .formulaOne rfl) where
  right := formulaZero

def formulaBodyTensorEquation :
    Equation description (Fn.op .formulaBody) SortCode.formula
      formulaBodyPlanLocal (Subtype.mk .formulaTensor rfl) where
  right := formulaZero

def formulaBodyLolliEquation :
    Equation description (Fn.op .formulaBody) SortCode.formula
      formulaBodyPlanLocal (Subtype.mk .formulaLolli rfl) where
  right := formulaZero

def formulaBodyConjEquation :
    Equation description (Fn.op .formulaBody) SortCode.formula
      formulaBodyPlanLocal (Subtype.mk .formulaConj rfl) where
  right := formulaZero

def formulaBodyPlusEquation :
    Equation description (Fn.op .formulaBody) SortCode.formula
      formulaBodyPlanLocal (Subtype.mk .formulaPlus rfl) where
  right := formulaZero

def formulaBodyTopEquation :
    Equation description (Fn.op .formulaBody) SortCode.formula
      formulaBodyPlanLocal (Subtype.mk .formulaTop rfl) where
  right := formulaZero

def formulaBodyZeroEquation :
    Equation description (Fn.op .formulaBody) SortCode.formula
      formulaBodyPlanLocal (Subtype.mk .formulaZero rfl) where
  right := formulaZero

def formulaBodyBangEquation :
    Equation description (Fn.op .formulaBody) SortCode.formula
      formulaBodyPlanLocal (Subtype.mk .formulaBang rfl) where
  right := fieldTerm (params := []) .formulaBang (Fin.mk 0 (by decide))

def formulaBodyDefinition : FunctionDefinition description where
  function := Fn.op .formulaBody
  recursiveSort := SortCode.formula
  plan := formulaBodyPlanLocal
  equation
    | (Subtype.mk .formulaAtom _) => formulaBodyAtomEquation
    | (Subtype.mk .formulaOne _) => formulaBodyOneEquation
    | (Subtype.mk .formulaTensor _) => formulaBodyTensorEquation
    | (Subtype.mk .formulaLolli _) => formulaBodyLolliEquation
    | (Subtype.mk .formulaConj _) => formulaBodyConjEquation
    | (Subtype.mk .formulaPlus _) => formulaBodyPlusEquation
    | (Subtype.mk .formulaTop _) => formulaBodyTopEquation
    | (Subtype.mk .formulaZero _) => formulaBodyZeroEquation
    | (Subtype.mk .formulaBang _) => formulaBodyBangEquation

def formulaBodyStrict : formulaBodyDefinition.StrictDefinition where
  strict
    | (Subtype.mk .formulaAtom _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .formulaOne _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .formulaTensor _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .formulaLolli _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .formulaConj _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .formulaPlus _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .formulaTop _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .formulaZero _) => strictFormulaZero (by intro equal; cases equal)
    | (Subtype.mk .formulaBang _) => FunctionDefinition.StrictBody.var _

def formulaBodyChecked : CheckedDefinition definitionRank formulaBodyDefinition where
  strict := formulaBodyStrict
  ordered
    | (Subtype.mk .formulaAtom _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaBodyDefinition])
    | (Subtype.mk .formulaOne _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaBodyDefinition])
    | (Subtype.mk .formulaTensor _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaBodyDefinition])
    | (Subtype.mk .formulaLolli _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaBodyDefinition])
    | (Subtype.mk .formulaConj _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaBodyDefinition])
    | (Subtype.mk .formulaPlus _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaBodyDefinition])
    | (Subtype.mk .formulaTop _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaBodyDefinition])
    | (Subtype.mk .formulaZero _) => orderedFormulaZero (by intro equal; cases equal)
        (by simp [definitionRank, formulaBodyDefinition])
    | (Subtype.mk .formulaBang _) => FunctionDefinition.HelperOrdered.var _

/- The remaining definitions use ordinary constructor applications.  These
two proof-search tactics construct the strict or rank-decreasing argument
proofs.  Local assumptions supply recursive-call proofs explicitly, so
questionable self-recursion is never hidden by search. -/
syntax "proofcheck_strict" : tactic
macro_rules
  | `(tactic| proofcheck_strict) => `(tactic| first
      | assumption
      | exact FunctionDefinition.StrictBody.var _
      | (apply FunctionDefinition.StrictBody.other <;>
          (first
            | decide
            | (intro index
               dsimp only [at0, at1, at2, at3, at5]
               first
                 | exact Fin.elim0 index
                 | (split <;> proofcheck_strict)))))

syntax "proofcheck_ordered" : tactic
macro_rules
  | `(tactic| proofcheck_ordered) => `(tactic| first
      | assumption
      | exact FunctionDefinition.HelperOrdered.var _
      | (first
          | (apply FunctionDefinition.HelperOrdered.other (sort := SortCode.mode))
          | (apply FunctionDefinition.HelperOrdered.other (sort := SortCode.formula))
          | (apply FunctionDefinition.HelperOrdered.other (sort := SortCode.context))
          | (apply FunctionDefinition.HelperOrdered.other (sort := SortCode.label))
          | (apply FunctionDefinition.HelperOrdered.other (sort := SortCode.verdict))
          | (apply FunctionDefinition.HelperOrdered.other (sort := SortCode.witness))
          | (apply FunctionDefinition.HelperOrdered.other (sort := SortCode.proof))) <;>
          all_goals (first
            | decide
            | (simp [definitionRank]; done)
            | (intro index
               dsimp only [at0, at1, at2, at3, at5]
               first
                 | exact Fin.elim0 index
                 | (split <;> proofcheck_ordered))))

abbrev modeTagCall {V : List SortCode} (mode : Term signature V .mode) :
    Term signature V .label :=
  Term.apply (signature := signature) (Fn.op .modeTag) (at1 mode)

abbrev modeEqualCall {V : List SortCode}
    (left right : Term signature V .mode) : Term signature V .verdict :=
  Term.apply (signature := signature) (Fn.op .modeEqual) (at2 left right)

abbrev formulaTagCall {V : List SortCode}
    (formula : Term signature V .formula) : Term signature V .label :=
  Term.apply (signature := signature) (Fn.op .formulaTag) (at1 formula)

abbrev formulaDataCall {V : List SortCode}
    (formula : Term signature V .formula) : Term signature V .label :=
  Term.apply (signature := signature) (Fn.op .formulaData) (at1 formula)

abbrev formulaLeftCall {V : List SortCode}
    (formula : Term signature V .formula) : Term signature V .formula :=
  Term.apply (signature := signature) (Fn.op .formulaLeft) (at1 formula)

abbrev formulaRightCall {V : List SortCode}
    (formula : Term signature V .formula) : Term signature V .formula :=
  Term.apply (signature := signature) (Fn.op .formulaRight) (at1 formula)

abbrev formulaBodyCall {V : List SortCode}
    (formula : Term signature V .formula) : Term signature V .formula :=
  Term.apply (signature := signature) (Fn.op .formulaBody) (at1 formula)

abbrev formulaEqualCall {V : List SortCode}
    (left right : Term signature V .formula) : Term signature V .verdict :=
  Term.apply (signature := signature) (Fn.op .formulaEqual) (at2 left right)

abbrev contextTagCall {V : List SortCode}
    (context : Term signature V .context) : Term signature V .label :=
  Term.apply (signature := signature) (Fn.op .contextTag) (at1 context)

abbrev contextHeadCall {V : List SortCode}
    (context : Term signature V .context) : Term signature V .formula :=
  Term.apply (signature := signature) (Fn.op .contextHead) (at1 context)

abbrev contextTailCall {V : List SortCode}
    (context : Term signature V .context) : Term signature V .context :=
  Term.apply (signature := signature) (Fn.op .contextTail) (at1 context)

abbrev contextEqualCall {V : List SortCode}
    (left right : Term signature V .context) : Term signature V .verdict :=
  Term.apply (signature := signature) (Fn.op .contextEqual) (at2 left right)

abbrev contextAppendCall {V : List SortCode}
    (left right : Term signature V .context) : Term signature V .context :=
  Term.apply (signature := signature) (Fn.op .contextAppend) (at2 left right)

abbrev contextConsCall {V : List SortCode}
    (head : Term signature V .formula) (tail : Term signature V .context) :
    Term signature V .context :=
  Term.apply (signature := signature) (Fn.ctor .contextCons) (at2 head tail)

abbrev witnessSourceCall {V : List SortCode}
    (witness : Term signature V .witness) : Term signature V .context :=
  Term.apply (signature := signature) (Fn.op .witnessSource) (at1 witness)

abbrev witnessTargetCall {V : List SortCode}
    (witness : Term signature V .witness) : Term signature V .context :=
  Term.apply (signature := signature) (Fn.op .witnessTarget) (at1 witness)

abbrev witnessCheckCall {V : List SortCode}
    (witness : Term signature V .witness) : Term signature V .verdict :=
  Term.apply (signature := signature) (Fn.op .witnessCheck) (at1 witness)

abbrev proofModeCall {V : List SortCode}
    (proof : Term signature V .proof) : Term signature V .mode :=
  Term.apply (signature := signature) (Fn.op .proofMode) (at1 proof)

abbrev proofContextCall {V : List SortCode}
    (proof : Term signature V .proof) : Term signature V .context :=
  Term.apply (signature := signature) (Fn.op .proofContext) (at1 proof)

abbrev proofFormulaCall {V : List SortCode}
    (proof : Term signature V .proof) : Term signature V .formula :=
  Term.apply (signature := signature) (Fn.op .proofFormula) (at1 proof)

abbrev proofCheckCall {V : List SortCode}
    (proof : Term signature V .proof) : Term signature V .verdict :=
  Term.apply (signature := signature) (Fn.op .proofCheck) (at1 proof)

abbrev proofHeightCall {V : List SortCode}
    (proof : Term signature V .proof) : Term signature V .label :=
  Term.apply (signature := signature) (Fn.op .proofHeight) (at1 proof)

abbrev labelMaxCall {V : List SortCode}
    (left right : Term signature V .label) : Term signature V .label :=
  Term.apply (signature := signature) (Fn.op .labelMax) (at2 left right)

abbrev formulaTensorCall {V : List SortCode}
    (left right : Term signature V .formula) : Term signature V .formula :=
  Term.apply (signature := signature) (Fn.ctor .formulaTensor) (at2 left right)

abbrev modeEqualPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .modeEqual) SortCode.mode := modeEqualPlan

abbrev modeEqualFullRight : Term signature
    (constructorFields .modeFull ++ modeEqualPlanLocal.parameterSorts) .verdict :=
  labelEqualCall labelZero
    (modeTagCall (parameterTerm (params := modeEqualPlanLocal.parameterSorts)
      .modeFull (Fin.mk 0 (by decide))))

abbrev modeEqualFreeRight : Term signature
    (constructorFields .modeFree ++ modeEqualPlanLocal.parameterSorts) .verdict :=
  labelEqualCall (labelSucc labelZero)
    (modeTagCall (parameterTerm (params := modeEqualPlanLocal.parameterSorts)
      .modeFree (Fin.mk 0 (by decide))))

def modeEqualFullEquation :
    Equation description (Fn.op .modeEqual) SortCode.mode
      modeEqualPlanLocal (Subtype.mk .modeFull rfl) where
  right := modeEqualFullRight

def modeEqualFreeEquation :
    Equation description (Fn.op .modeEqual) SortCode.mode
      modeEqualPlanLocal (Subtype.mk .modeFree rfl) where
  right := modeEqualFreeRight

def modeEqualDefinition : FunctionDefinition description where
  function := Fn.op .modeEqual
  recursiveSort := SortCode.mode
  plan := modeEqualPlanLocal
  equation
    | (Subtype.mk .modeFull _) => modeEqualFullEquation
    | (Subtype.mk .modeFree _) => modeEqualFreeEquation

def modeEqualStrict : modeEqualDefinition.StrictDefinition where
  strict
    | (Subtype.mk .modeFull _) => by
        change modeEqualDefinition.StrictBody
          (constructor := (Subtype.mk .modeFull rfl)) modeEqualFullRight
        unfold modeEqualFullRight labelEqualCall modeTagCall
        proofcheck_strict
    | (Subtype.mk .modeFree _) => by
        change modeEqualDefinition.StrictBody
          (constructor := (Subtype.mk .modeFree rfl)) modeEqualFreeRight
        unfold modeEqualFreeRight labelEqualCall modeTagCall
        proofcheck_strict

def modeEqualChecked : CheckedDefinition definitionRank modeEqualDefinition where
  strict := modeEqualStrict
  ordered
    | (Subtype.mk .modeFull _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .modeEqual) modeEqualFullRight
        unfold modeEqualFullRight labelEqualCall modeTagCall
        proofcheck_ordered
    | (Subtype.mk .modeFree _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .modeEqual) modeEqualFreeRight
        unfold modeEqualFreeRight labelEqualCall modeTagCall
        proofcheck_ordered

abbrev formulaEqualPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .formulaEqual) SortCode.formula := formulaEqualPlan

abbrev formulaEqualRight (constructor : Constructor) (code : Nat)
    (payload : Term signature
      (constructorFields constructor ++ formulaEqualPlanLocal.parameterSorts) .verdict) :
    Term signature
      (constructorFields constructor ++ formulaEqualPlanLocal.parameterSorts) .verdict :=
  verdictAndCall
    (labelEqualCall (labelCodeTerm code)
      (formulaTagCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
        constructor (Fin.mk 0 (by decide)))))
    payload

abbrev formulaEqualAtomRight : Term signature
    (constructorFields .formulaAtom ++ formulaEqualPlanLocal.parameterSorts) .verdict :=
  formulaEqualRight .formulaAtom 0
    (labelEqualCall
      (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaAtom (Fin.mk 0 (by decide)))
      (formulaDataCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaAtom (Fin.mk 0 (by decide)))))

abbrev formulaEqualOneRight : Term signature
    (constructorFields .formulaOne ++ formulaEqualPlanLocal.parameterSorts) .verdict :=
  formulaEqualRight .formulaOne 1 verdictTrue

abbrev formulaEqualTensorRight : Term signature
    (constructorFields .formulaTensor ++ formulaEqualPlanLocal.parameterSorts) .verdict :=
  formulaEqualRight .formulaTensor 2
    (verdictAndCall
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaTensor (Fin.mk 0 (by decide)))
        (formulaLeftCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaTensor (Fin.mk 0 (by decide)))))
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaTensor (Fin.mk 1 (by decide)))
        (formulaRightCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaTensor (Fin.mk 0 (by decide))))))

abbrev formulaEqualLolliRight : Term signature
    (constructorFields .formulaLolli ++ formulaEqualPlanLocal.parameterSorts) .verdict :=
  formulaEqualRight .formulaLolli 3
    (verdictAndCall
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaLolli (Fin.mk 0 (by decide)))
        (formulaLeftCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaLolli (Fin.mk 0 (by decide)))))
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaLolli (Fin.mk 1 (by decide)))
        (formulaRightCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaLolli (Fin.mk 0 (by decide))))))

abbrev formulaEqualConjRight : Term signature
    (constructorFields .formulaConj ++ formulaEqualPlanLocal.parameterSorts) .verdict :=
  formulaEqualRight .formulaConj 4
    (verdictAndCall
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaConj (Fin.mk 0 (by decide)))
        (formulaLeftCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaConj (Fin.mk 0 (by decide)))))
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaConj (Fin.mk 1 (by decide)))
        (formulaRightCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaConj (Fin.mk 0 (by decide))))))

abbrev formulaEqualPlusRight : Term signature
    (constructorFields .formulaPlus ++ formulaEqualPlanLocal.parameterSorts) .verdict :=
  formulaEqualRight .formulaPlus 5
    (verdictAndCall
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaPlus (Fin.mk 0 (by decide)))
        (formulaLeftCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaPlus (Fin.mk 0 (by decide)))))
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaPlus (Fin.mk 1 (by decide)))
        (formulaRightCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaPlus (Fin.mk 0 (by decide))))))

abbrev formulaEqualTopRight : Term signature
    (constructorFields .formulaTop ++ formulaEqualPlanLocal.parameterSorts) .verdict :=
  formulaEqualRight .formulaTop 6 verdictTrue

abbrev formulaEqualZeroRight : Term signature
    (constructorFields .formulaZero ++ formulaEqualPlanLocal.parameterSorts) .verdict :=
  formulaEqualRight .formulaZero 7 verdictTrue

abbrev formulaEqualBangRight : Term signature
    (constructorFields .formulaBang ++ formulaEqualPlanLocal.parameterSorts) .verdict :=
  formulaEqualRight .formulaBang 8
    (formulaEqualCall
      (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaBang (Fin.mk 0 (by decide)))
      (formulaBodyCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaBang (Fin.mk 0 (by decide)))))

def formulaEqualAtomEquation :
    Equation description (Fn.op .formulaEqual) SortCode.formula
      formulaEqualPlanLocal (Subtype.mk .formulaAtom rfl) where
  right := formulaEqualAtomRight

def formulaEqualOneEquation :
    Equation description (Fn.op .formulaEqual) SortCode.formula
      formulaEqualPlanLocal (Subtype.mk .formulaOne rfl) where
  right := formulaEqualOneRight

def formulaEqualTensorEquation :
    Equation description (Fn.op .formulaEqual) SortCode.formula
      formulaEqualPlanLocal (Subtype.mk .formulaTensor rfl) where
  right := formulaEqualTensorRight

def formulaEqualLolliEquation :
    Equation description (Fn.op .formulaEqual) SortCode.formula
      formulaEqualPlanLocal (Subtype.mk .formulaLolli rfl) where
  right := formulaEqualLolliRight

def formulaEqualConjEquation :
    Equation description (Fn.op .formulaEqual) SortCode.formula
      formulaEqualPlanLocal (Subtype.mk .formulaConj rfl) where
  right := formulaEqualConjRight

def formulaEqualPlusEquation :
    Equation description (Fn.op .formulaEqual) SortCode.formula
      formulaEqualPlanLocal (Subtype.mk .formulaPlus rfl) where
  right := formulaEqualPlusRight

def formulaEqualTopEquation :
    Equation description (Fn.op .formulaEqual) SortCode.formula
      formulaEqualPlanLocal (Subtype.mk .formulaTop rfl) where
  right := formulaEqualTopRight

def formulaEqualZeroEquation :
    Equation description (Fn.op .formulaEqual) SortCode.formula
      formulaEqualPlanLocal (Subtype.mk .formulaZero rfl) where
  right := formulaEqualZeroRight

def formulaEqualBangEquation :
    Equation description (Fn.op .formulaEqual) SortCode.formula
      formulaEqualPlanLocal (Subtype.mk .formulaBang rfl) where
  right := formulaEqualBangRight

def formulaEqualDefinition : FunctionDefinition description where
  function := Fn.op .formulaEqual
  recursiveSort := SortCode.formula
  plan := formulaEqualPlanLocal
  equation
    | (Subtype.mk .formulaAtom _) => formulaEqualAtomEquation
    | (Subtype.mk .formulaOne _) => formulaEqualOneEquation
    | (Subtype.mk .formulaTensor _) => formulaEqualTensorEquation
    | (Subtype.mk .formulaLolli _) => formulaEqualLolliEquation
    | (Subtype.mk .formulaConj _) => formulaEqualConjEquation
    | (Subtype.mk .formulaPlus _) => formulaEqualPlusEquation
    | (Subtype.mk .formulaTop _) => formulaEqualTopEquation
    | (Subtype.mk .formulaZero _) => formulaEqualZeroEquation
    | (Subtype.mk .formulaBang _) => formulaEqualBangEquation

def strictFormulaEqualTensorLeft :
    formulaEqualDefinition.StrictBody
      (constructor := (Subtype.mk .formulaTensor rfl))
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaTensor (Fin.mk 0 (by decide)))
        (formulaLeftCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaTensor (Fin.mk 0 (by decide))))) := by
  unfold formulaEqualCall
  refine FunctionDefinition.StrictBody.self
    (definition := formulaEqualDefinition)
    (constructor := (Subtype.mk .formulaTensor rfl))
    (arguments := at2
      (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaTensor (Fin.mk 0 (by decide)))
      (formulaLeftCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaTensor (Fin.mk 0 (by decide)))))
    ?_ ?_
  next =>
    intro index
    dsimp only [at2]
    split <;> proofcheck_strict
  next =>
    exact { index := Fin.mk 0 (by decide), sameSort := rfl, term_eq := rfl }

def strictFormulaEqualTensorRightChild :
    formulaEqualDefinition.StrictBody
      (constructor := (Subtype.mk .formulaTensor rfl))
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaTensor (Fin.mk 1 (by decide)))
        (formulaRightCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaTensor (Fin.mk 0 (by decide))))) := by
  unfold formulaEqualCall
  refine FunctionDefinition.StrictBody.self
    (definition := formulaEqualDefinition)
    (constructor := (Subtype.mk .formulaTensor rfl))
    (arguments := at2
      (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaTensor (Fin.mk 1 (by decide)))
      (formulaRightCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaTensor (Fin.mk 0 (by decide)))))
    ?_ ?_
  next =>
    intro index
    dsimp only [at2]
    split <;> proofcheck_strict
  next =>
    exact { index := Fin.mk 1 (by decide), sameSort := rfl, term_eq := rfl }

def strictFormulaEqualLolliLeft :
    formulaEqualDefinition.StrictBody
      (constructor := (Subtype.mk .formulaLolli rfl))
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaLolli (Fin.mk 0 (by decide)))
        (formulaLeftCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaLolli (Fin.mk 0 (by decide))))) := by
  unfold formulaEqualCall
  refine FunctionDefinition.StrictBody.self
    (definition := formulaEqualDefinition)
    (constructor := (Subtype.mk .formulaLolli rfl))
    (arguments := at2
      (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaLolli (Fin.mk 0 (by decide)))
      (formulaLeftCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaLolli (Fin.mk 0 (by decide)))))
    ?_ ?_
  next =>
    intro index
    dsimp only [at2]
    split <;> proofcheck_strict
  next =>
    exact { index := Fin.mk 0 (by decide), sameSort := rfl, term_eq := rfl }

def strictFormulaEqualLolliRightChild :
    formulaEqualDefinition.StrictBody
      (constructor := (Subtype.mk .formulaLolli rfl))
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaLolli (Fin.mk 1 (by decide)))
        (formulaRightCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaLolli (Fin.mk 0 (by decide))))) := by
  unfold formulaEqualCall
  refine FunctionDefinition.StrictBody.self
    (definition := formulaEqualDefinition)
    (constructor := (Subtype.mk .formulaLolli rfl))
    (arguments := at2
      (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaLolli (Fin.mk 1 (by decide)))
      (formulaRightCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaLolli (Fin.mk 0 (by decide)))))
    ?_ ?_
  next =>
    intro index
    dsimp only [at2]
    split <;> proofcheck_strict
  next =>
    exact { index := Fin.mk 1 (by decide), sameSort := rfl, term_eq := rfl }

def strictFormulaEqualConjLeft :
    formulaEqualDefinition.StrictBody
      (constructor := (Subtype.mk .formulaConj rfl))
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaConj (Fin.mk 0 (by decide)))
        (formulaLeftCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaConj (Fin.mk 0 (by decide))))) := by
  unfold formulaEqualCall
  refine FunctionDefinition.StrictBody.self
    (definition := formulaEqualDefinition)
    (constructor := (Subtype.mk .formulaConj rfl))
    (arguments := at2
      (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaConj (Fin.mk 0 (by decide)))
      (formulaLeftCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaConj (Fin.mk 0 (by decide)))))
    ?_ ?_
  next =>
    intro index
    dsimp only [at2]
    split <;> proofcheck_strict
  next =>
    exact { index := Fin.mk 0 (by decide), sameSort := rfl, term_eq := rfl }

def strictFormulaEqualConjRightChild :
    formulaEqualDefinition.StrictBody
      (constructor := (Subtype.mk .formulaConj rfl))
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaConj (Fin.mk 1 (by decide)))
        (formulaRightCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaConj (Fin.mk 0 (by decide))))) := by
  unfold formulaEqualCall
  refine FunctionDefinition.StrictBody.self
    (definition := formulaEqualDefinition)
    (constructor := (Subtype.mk .formulaConj rfl))
    (arguments := at2
      (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaConj (Fin.mk 1 (by decide)))
      (formulaRightCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaConj (Fin.mk 0 (by decide)))))
    ?_ ?_
  next =>
    intro index
    dsimp only [at2]
    split <;> proofcheck_strict
  next =>
    exact { index := Fin.mk 1 (by decide), sameSort := rfl, term_eq := rfl }

def strictFormulaEqualPlusLeft :
    formulaEqualDefinition.StrictBody
      (constructor := (Subtype.mk .formulaPlus rfl))
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaPlus (Fin.mk 0 (by decide)))
        (formulaLeftCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaPlus (Fin.mk 0 (by decide))))) := by
  unfold formulaEqualCall
  refine FunctionDefinition.StrictBody.self
    (definition := formulaEqualDefinition)
    (constructor := (Subtype.mk .formulaPlus rfl))
    (arguments := at2
      (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaPlus (Fin.mk 0 (by decide)))
      (formulaLeftCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaPlus (Fin.mk 0 (by decide)))))
    ?_ ?_
  next =>
    intro index
    dsimp only [at2]
    split <;> proofcheck_strict
  next =>
    exact { index := Fin.mk 0 (by decide), sameSort := rfl, term_eq := rfl }

def strictFormulaEqualPlusRightChild :
    formulaEqualDefinition.StrictBody
      (constructor := (Subtype.mk .formulaPlus rfl))
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaPlus (Fin.mk 1 (by decide)))
        (formulaRightCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaPlus (Fin.mk 0 (by decide))))) := by
  unfold formulaEqualCall
  refine FunctionDefinition.StrictBody.self
    (definition := formulaEqualDefinition)
    (constructor := (Subtype.mk .formulaPlus rfl))
    (arguments := at2
      (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaPlus (Fin.mk 1 (by decide)))
      (formulaRightCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaPlus (Fin.mk 0 (by decide)))))
    ?_ ?_
  next =>
    intro index
    dsimp only [at2]
    split <;> proofcheck_strict
  next =>
    exact { index := Fin.mk 1 (by decide), sameSort := rfl, term_eq := rfl }

def strictFormulaEqualBangChild :
    formulaEqualDefinition.StrictBody
      (constructor := (Subtype.mk .formulaBang rfl))
      (formulaEqualCall
        (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaBang (Fin.mk 0 (by decide)))
        (formulaBodyCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
          .formulaBang (Fin.mk 0 (by decide))))) := by
  unfold formulaEqualCall
  refine FunctionDefinition.StrictBody.self
    (definition := formulaEqualDefinition)
    (constructor := (Subtype.mk .formulaBang rfl))
    (arguments := at2
      (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaBang (Fin.mk 0 (by decide)))
      (formulaBodyCall (parameterTerm (params := formulaEqualPlanLocal.parameterSorts)
        .formulaBang (Fin.mk 0 (by decide)))))
    ?_ ?_
  next =>
    intro index
    dsimp only [at2]
    split <;> proofcheck_strict
  next =>
    exact { index := Fin.mk 0 (by decide), sameSort := rfl, term_eq := rfl }

def formulaEqualStrict : formulaEqualDefinition.StrictDefinition where
  strict
    | (Subtype.mk .formulaAtom _) => by
        change formulaEqualDefinition.StrictBody
          (constructor := (Subtype.mk .formulaAtom rfl)) formulaEqualAtomRight
        unfold formulaEqualAtomRight formulaEqualRight verdictAndCall labelEqualCall
          formulaTagCall formulaDataCall
        proofcheck_strict
    | (Subtype.mk .formulaOne _) => by
        change formulaEqualDefinition.StrictBody
          (constructor := (Subtype.mk .formulaOne rfl)) formulaEqualOneRight
        unfold formulaEqualOneRight formulaEqualRight verdictAndCall labelEqualCall
          formulaTagCall
        proofcheck_strict
    | (Subtype.mk .formulaTensor _) => by
        let leftStrict := strictFormulaEqualTensorLeft
        let rightStrict := strictFormulaEqualTensorRightChild
        change formulaEqualDefinition.StrictBody
          (constructor := (Subtype.mk .formulaTensor rfl)) formulaEqualTensorRight
        unfold formulaEqualTensorRight formulaEqualRight verdictAndCall labelEqualCall
          formulaTagCall
        proofcheck_strict
    | (Subtype.mk .formulaLolli _) => by
        let leftStrict := strictFormulaEqualLolliLeft
        let rightStrict := strictFormulaEqualLolliRightChild
        change formulaEqualDefinition.StrictBody
          (constructor := (Subtype.mk .formulaLolli rfl)) formulaEqualLolliRight
        unfold formulaEqualLolliRight formulaEqualRight verdictAndCall labelEqualCall
          formulaTagCall
        proofcheck_strict
    | (Subtype.mk .formulaConj _) => by
        let leftStrict := strictFormulaEqualConjLeft
        let rightStrict := strictFormulaEqualConjRightChild
        change formulaEqualDefinition.StrictBody
          (constructor := (Subtype.mk .formulaConj rfl)) formulaEqualConjRight
        unfold formulaEqualConjRight formulaEqualRight verdictAndCall labelEqualCall
          formulaTagCall
        proofcheck_strict
    | (Subtype.mk .formulaPlus _) => by
        let leftStrict := strictFormulaEqualPlusLeft
        let rightStrict := strictFormulaEqualPlusRightChild
        change formulaEqualDefinition.StrictBody
          (constructor := (Subtype.mk .formulaPlus rfl)) formulaEqualPlusRight
        unfold formulaEqualPlusRight formulaEqualRight verdictAndCall labelEqualCall
          formulaTagCall
        proofcheck_strict
    | (Subtype.mk .formulaTop _) => by
        change formulaEqualDefinition.StrictBody
          (constructor := (Subtype.mk .formulaTop rfl)) formulaEqualTopRight
        unfold formulaEqualTopRight formulaEqualRight verdictAndCall labelEqualCall
          formulaTagCall
        proofcheck_strict
    | (Subtype.mk .formulaZero _) => by
        change formulaEqualDefinition.StrictBody
          (constructor := (Subtype.mk .formulaZero rfl)) formulaEqualZeroRight
        unfold formulaEqualZeroRight formulaEqualRight verdictAndCall labelEqualCall
          formulaTagCall
        proofcheck_strict
    | (Subtype.mk .formulaBang _) => by
        let childStrict := strictFormulaEqualBangChild
        change formulaEqualDefinition.StrictBody
          (constructor := (Subtype.mk .formulaBang rfl)) formulaEqualBangRight
        unfold formulaEqualBangRight formulaEqualRight verdictAndCall labelEqualCall
          formulaTagCall
        proofcheck_strict

theorem orderedFormulaEqualCall
    {V : List SortCode} (left right : Term signature V .formula)
    (leftOrdered : FunctionDefinition.HelperOrdered definitionRank
      formulaEqualDefinition.function left)
    (rightOrdered : FunctionDefinition.HelperOrdered definitionRank
      formulaEqualDefinition.function right) :
    FunctionDefinition.HelperOrdered definitionRank
      formulaEqualDefinition.function (formulaEqualCall left right) := by
  unfold formulaEqualCall
  apply FunctionDefinition.HelperOrdered.self (sort := SortCode.verdict)
  intro index
  dsimp only [at2]
  split
  next =>
    exact leftOrdered
  next =>
    exact rightOrdered

theorem formulaEqualOrdered
    (constructor : description.ConstructorAt SortCode.formula) :
    FunctionDefinition.HelperOrdered definitionRank formulaEqualDefinition.function
      (formulaEqualDefinition.equation constructor).right := by
  cases constructor with | mk symbol result =>
  cases symbol
  case formulaAtom =>
      cases result
      change FunctionDefinition.HelperOrdered definitionRank
        formulaEqualDefinition.function formulaEqualAtomRight
      unfold formulaEqualAtomRight formulaEqualRight verdictAndCall labelEqualCall
        formulaTagCall formulaDataCall
      proofcheck_ordered
  case formulaOne =>
      cases result
      change FunctionDefinition.HelperOrdered definitionRank
        formulaEqualDefinition.function formulaEqualOneRight
      unfold formulaEqualOneRight formulaEqualRight verdictAndCall labelEqualCall
        formulaTagCall
      proofcheck_ordered
  case formulaTensor =>
      cases result
      let leftOrdered : FunctionDefinition.HelperOrdered definitionRank
          formulaEqualDefinition.function
          (formulaEqualCall
            (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
              .formulaTensor (Fin.mk 0 (by decide)))
            (formulaLeftCall (parameterTerm
              (params := formulaEqualPlanLocal.parameterSorts)
              .formulaTensor (Fin.mk 0 (by decide))))) :=
        orderedFormulaEqualCall _ _ (by proofcheck_ordered)
          (by proofcheck_ordered)
      let rightOrdered : FunctionDefinition.HelperOrdered definitionRank
          formulaEqualDefinition.function
          (formulaEqualCall
            (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
              .formulaTensor (Fin.mk 1 (by decide)))
            (formulaRightCall (parameterTerm
              (params := formulaEqualPlanLocal.parameterSorts)
              .formulaTensor (Fin.mk 0 (by decide))))) :=
        orderedFormulaEqualCall _ _ (by proofcheck_ordered)
          (by proofcheck_ordered)
      change FunctionDefinition.HelperOrdered definitionRank
        formulaEqualDefinition.function formulaEqualTensorRight
      unfold formulaEqualTensorRight formulaEqualRight verdictAndCall labelEqualCall
        formulaTagCall
      proofcheck_ordered
  case formulaLolli =>
      cases result
      let leftOrdered : FunctionDefinition.HelperOrdered definitionRank
          formulaEqualDefinition.function
          (formulaEqualCall
            (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
              .formulaLolli (Fin.mk 0 (by decide)))
            (formulaLeftCall (parameterTerm
              (params := formulaEqualPlanLocal.parameterSorts)
              .formulaLolli (Fin.mk 0 (by decide))))) :=
        orderedFormulaEqualCall _ _ (by proofcheck_ordered)
          (by proofcheck_ordered)
      let rightOrdered : FunctionDefinition.HelperOrdered definitionRank
          formulaEqualDefinition.function
          (formulaEqualCall
            (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
              .formulaLolli (Fin.mk 1 (by decide)))
            (formulaRightCall (parameterTerm
              (params := formulaEqualPlanLocal.parameterSorts)
              .formulaLolli (Fin.mk 0 (by decide))))) :=
        orderedFormulaEqualCall _ _ (by proofcheck_ordered)
          (by proofcheck_ordered)
      change FunctionDefinition.HelperOrdered definitionRank
        formulaEqualDefinition.function formulaEqualLolliRight
      unfold formulaEqualLolliRight formulaEqualRight verdictAndCall labelEqualCall
        formulaTagCall
      proofcheck_ordered
  case formulaConj =>
      cases result
      let leftOrdered : FunctionDefinition.HelperOrdered definitionRank
          formulaEqualDefinition.function
          (formulaEqualCall
            (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
              .formulaConj (Fin.mk 0 (by decide)))
            (formulaLeftCall (parameterTerm
              (params := formulaEqualPlanLocal.parameterSorts)
              .formulaConj (Fin.mk 0 (by decide))))) :=
        orderedFormulaEqualCall _ _ (by proofcheck_ordered)
          (by proofcheck_ordered)
      let rightOrdered : FunctionDefinition.HelperOrdered definitionRank
          formulaEqualDefinition.function
          (formulaEqualCall
            (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
              .formulaConj (Fin.mk 1 (by decide)))
            (formulaRightCall (parameterTerm
              (params := formulaEqualPlanLocal.parameterSorts)
              .formulaConj (Fin.mk 0 (by decide))))) :=
        orderedFormulaEqualCall _ _ (by proofcheck_ordered)
          (by proofcheck_ordered)
      change FunctionDefinition.HelperOrdered definitionRank
        formulaEqualDefinition.function formulaEqualConjRight
      unfold formulaEqualConjRight formulaEqualRight verdictAndCall labelEqualCall
        formulaTagCall
      proofcheck_ordered
  case formulaPlus =>
      cases result
      let leftOrdered : FunctionDefinition.HelperOrdered definitionRank
          formulaEqualDefinition.function
          (formulaEqualCall
            (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
              .formulaPlus (Fin.mk 0 (by decide)))
            (formulaLeftCall (parameterTerm
              (params := formulaEqualPlanLocal.parameterSorts)
              .formulaPlus (Fin.mk 0 (by decide))))) :=
        orderedFormulaEqualCall _ _ (by proofcheck_ordered)
          (by proofcheck_ordered)
      let rightOrdered : FunctionDefinition.HelperOrdered definitionRank
          formulaEqualDefinition.function
          (formulaEqualCall
            (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
              .formulaPlus (Fin.mk 1 (by decide)))
            (formulaRightCall (parameterTerm
              (params := formulaEqualPlanLocal.parameterSorts)
              .formulaPlus (Fin.mk 0 (by decide))))) :=
        orderedFormulaEqualCall _ _ (by proofcheck_ordered)
          (by proofcheck_ordered)
      change FunctionDefinition.HelperOrdered definitionRank
        formulaEqualDefinition.function formulaEqualPlusRight
      unfold formulaEqualPlusRight formulaEqualRight verdictAndCall labelEqualCall
        formulaTagCall
      proofcheck_ordered
  case formulaTop =>
      cases result
      change FunctionDefinition.HelperOrdered definitionRank
        formulaEqualDefinition.function formulaEqualTopRight
      unfold formulaEqualTopRight formulaEqualRight verdictAndCall labelEqualCall
        formulaTagCall
      proofcheck_ordered
  case formulaZero =>
      cases result
      change FunctionDefinition.HelperOrdered definitionRank
        formulaEqualDefinition.function formulaEqualZeroRight
      unfold formulaEqualZeroRight formulaEqualRight verdictAndCall labelEqualCall
        formulaTagCall
      proofcheck_ordered
  case formulaBang =>
      cases result
      let childOrdered : FunctionDefinition.HelperOrdered definitionRank
          formulaEqualDefinition.function
          (formulaEqualCall
            (fieldTerm (params := formulaEqualPlanLocal.parameterSorts)
              .formulaBang (Fin.mk 0 (by decide)))
            (formulaBodyCall (parameterTerm
              (params := formulaEqualPlanLocal.parameterSorts)
              .formulaBang (Fin.mk 0 (by decide))))) :=
        orderedFormulaEqualCall _ _ (by proofcheck_ordered)
          (by proofcheck_ordered)
      change FunctionDefinition.HelperOrdered definitionRank
        formulaEqualDefinition.function formulaEqualBangRight
      unfold formulaEqualBangRight formulaEqualRight verdictAndCall labelEqualCall
        formulaTagCall
      proofcheck_ordered
  all_goals cases result

def formulaEqualChecked : CheckedDefinition definitionRank formulaEqualDefinition where
  strict := formulaEqualStrict
  ordered := formulaEqualOrdered

abbrev contextTagPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .contextTag) SortCode.context := contextTagPlan

def contextTagNilEquation :
    Equation description (Fn.op .contextTag) SortCode.context
      contextTagPlanLocal (Subtype.mk .contextNil rfl) where
  right := labelZero

def contextTagConsEquation :
    Equation description (Fn.op .contextTag) SortCode.context
      contextTagPlanLocal (Subtype.mk .contextCons rfl) where
  right := labelSucc labelZero

def contextTagDefinition : FunctionDefinition description where
  function := Fn.op .contextTag
  recursiveSort := SortCode.context
  plan := contextTagPlanLocal
  equation
    | (Subtype.mk .contextNil _) => contextTagNilEquation
    | (Subtype.mk .contextCons _) => contextTagConsEquation

def contextTagStrict : contextTagDefinition.StrictDefinition where
  strict
    | (Subtype.mk .contextNil _) => by
        change contextTagDefinition.StrictBody
          (constructor := (Subtype.mk .contextNil rfl)) contextTagNilEquation.right
        unfold contextTagNilEquation
        proofcheck_strict
    | (Subtype.mk .contextCons _) => by
        change contextTagDefinition.StrictBody
          (constructor := (Subtype.mk .contextCons rfl)) contextTagConsEquation.right
        unfold contextTagConsEquation
        proofcheck_strict

def contextTagChecked : CheckedDefinition definitionRank contextTagDefinition where
  strict := contextTagStrict
  ordered
    | (Subtype.mk .contextNil _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .contextTag) contextTagNilEquation.right
        unfold contextTagNilEquation
        proofcheck_ordered
    | (Subtype.mk .contextCons _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .contextTag) contextTagConsEquation.right
        unfold contextTagConsEquation
        proofcheck_ordered

abbrev contextEqualPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .contextEqual) SortCode.context := contextEqualPlan

abbrev contextEqualNilRight : Term signature
    (constructorFields .contextNil ++ contextEqualPlanLocal.parameterSorts) .verdict :=
  labelEqualCall labelZero
    (contextTagCall (parameterTerm (params := contextEqualPlanLocal.parameterSorts)
      .contextNil (Fin.mk 0 (by decide))))

abbrev contextEqualConsRight : Term signature
    (constructorFields .contextCons ++ contextEqualPlanLocal.parameterSorts) .verdict :=
  verdictAndCall
    (labelEqualCall (labelSucc labelZero)
      (contextTagCall (parameterTerm (params := contextEqualPlanLocal.parameterSorts)
        .contextCons (Fin.mk 0 (by decide)))))
    (verdictAndCall
      (formulaEqualCall
        (fieldTerm (params := contextEqualPlanLocal.parameterSorts)
          .contextCons (Fin.mk 0 (by decide)))
        (contextHeadCall (parameterTerm (params := contextEqualPlanLocal.parameterSorts)
          .contextCons (Fin.mk 0 (by decide)))))
      (contextEqualCall
        (fieldTerm (params := contextEqualPlanLocal.parameterSorts)
          .contextCons (Fin.mk 1 (by decide)))
        (contextTailCall (parameterTerm (params := contextEqualPlanLocal.parameterSorts)
          .contextCons (Fin.mk 0 (by decide))))))

def contextEqualNilEquation :
    Equation description (Fn.op .contextEqual) SortCode.context
      contextEqualPlanLocal (Subtype.mk .contextNil rfl) where
  right := contextEqualNilRight

def contextEqualConsEquation :
    Equation description (Fn.op .contextEqual) SortCode.context
      contextEqualPlanLocal (Subtype.mk .contextCons rfl) where
  right := contextEqualConsRight

def contextEqualDefinition : FunctionDefinition description where
  function := Fn.op .contextEqual
  recursiveSort := SortCode.context
  plan := contextEqualPlanLocal
  equation
    | (Subtype.mk .contextNil _) => contextEqualNilEquation
    | (Subtype.mk .contextCons _) => contextEqualConsEquation

def strictContextEqualTail :
    contextEqualDefinition.StrictBody
      (constructor := (Subtype.mk .contextCons rfl))
      (contextEqualCall
        (fieldTerm (params := contextEqualPlanLocal.parameterSorts)
          .contextCons (Fin.mk 1 (by decide)))
        (contextTailCall (parameterTerm (params := contextEqualPlanLocal.parameterSorts)
          .contextCons (Fin.mk 0 (by decide))))) := by
  unfold contextEqualCall
  refine FunctionDefinition.StrictBody.self
    (definition := contextEqualDefinition)
    (constructor := (Subtype.mk .contextCons rfl))
    (arguments := at2
      (fieldTerm (params := contextEqualPlanLocal.parameterSorts)
        .contextCons (Fin.mk 1 (by decide)))
      (contextTailCall (parameterTerm (params := contextEqualPlanLocal.parameterSorts)
        .contextCons (Fin.mk 0 (by decide)))))
    ?_ ?_
  next =>
    intro index
    dsimp only [at2]
    split <;> proofcheck_strict
  next =>
    exact { index := Fin.mk 1 (by decide), sameSort := rfl, term_eq := rfl }

def contextEqualStrict : contextEqualDefinition.StrictDefinition where
  strict
    | (Subtype.mk .contextNil _) => by
        change contextEqualDefinition.StrictBody
          (constructor := (Subtype.mk .contextNil rfl)) contextEqualNilRight
        unfold contextEqualNilRight labelEqualCall contextTagCall
        proofcheck_strict
    | (Subtype.mk .contextCons _) => by
        let tailStrict := strictContextEqualTail
        change contextEqualDefinition.StrictBody
          (constructor := (Subtype.mk .contextCons rfl)) contextEqualConsRight
        unfold contextEqualConsRight verdictAndCall labelEqualCall contextTagCall
        proofcheck_strict

theorem orderedContextEqualCall
    {V : List SortCode} (left right : Term signature V .context)
    (leftOrdered : FunctionDefinition.HelperOrdered definitionRank
      contextEqualDefinition.function left)
    (rightOrdered : FunctionDefinition.HelperOrdered definitionRank
      contextEqualDefinition.function right) :
    FunctionDefinition.HelperOrdered definitionRank
      contextEqualDefinition.function (contextEqualCall left right) := by
  unfold contextEqualCall
  apply FunctionDefinition.HelperOrdered.self (sort := SortCode.verdict)
  intro index
  dsimp only [at2]
  split
  next =>
    exact leftOrdered
  next =>
    exact rightOrdered

def contextEqualChecked : CheckedDefinition definitionRank contextEqualDefinition where
  strict := contextEqualStrict
  ordered
    | (Subtype.mk .contextNil _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .contextEqual) contextEqualNilRight
        unfold contextEqualNilRight labelEqualCall contextTagCall
        proofcheck_ordered
    | (Subtype.mk .contextCons _) => by
        let tailOrdered : FunctionDefinition.HelperOrdered definitionRank
            contextEqualDefinition.function
            (contextEqualCall
              (fieldTerm (params := contextEqualPlanLocal.parameterSorts)
                .contextCons (Fin.mk 1 (by decide)))
              (contextTailCall (parameterTerm
                (params := contextEqualPlanLocal.parameterSorts)
                .contextCons (Fin.mk 0 (by decide))))) :=
          orderedContextEqualCall _ _ (by proofcheck_ordered)
            (by proofcheck_ordered)
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .contextEqual) contextEqualConsRight
        unfold contextEqualConsRight verdictAndCall labelEqualCall contextTagCall
        proofcheck_ordered

abbrev witnessSourcePlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .witnessSource) SortCode.witness := witnessSourcePlan

abbrev witnessSourceKeepRight : Term signature
    (constructorFields .witnessKeep ++ witnessSourcePlanLocal.parameterSorts) .context :=
  contextConsCall
    (fieldTerm (params := witnessSourcePlanLocal.parameterSorts)
      .witnessKeep (Fin.mk 0 (by decide)))
    (witnessSourceCall
      (fieldTerm (params := witnessSourcePlanLocal.parameterSorts)
        .witnessKeep (Fin.mk 1 (by decide))))

abbrev witnessSourceSwapRight : Term signature
    (constructorFields .witnessSwap ++ witnessSourcePlanLocal.parameterSorts) .context :=
  contextConsCall
    (fieldTerm (params := witnessSourcePlanLocal.parameterSorts)
      .witnessSwap (Fin.mk 0 (by decide)))
    (contextConsCall
      (fieldTerm (params := witnessSourcePlanLocal.parameterSorts)
        .witnessSwap (Fin.mk 1 (by decide)))
      (witnessSourceCall
        (fieldTerm (params := witnessSourcePlanLocal.parameterSorts)
          .witnessSwap (Fin.mk 2 (by decide)))))

abbrev witnessSourceTransRight : Term signature
    (constructorFields .witnessTrans ++ witnessSourcePlanLocal.parameterSorts) .context :=
  witnessSourceCall
    (fieldTerm (params := witnessSourcePlanLocal.parameterSorts)
      .witnessTrans (Fin.mk 1 (by decide)))

def witnessSourceEmptyEquation :
    Equation description (Fn.op .witnessSource) SortCode.witness
      witnessSourcePlanLocal (Subtype.mk .witnessEmpty rfl) where
  right := nil

def witnessSourceKeepEquation :
    Equation description (Fn.op .witnessSource) SortCode.witness
      witnessSourcePlanLocal (Subtype.mk .witnessKeep rfl) where
  right := witnessSourceKeepRight

def witnessSourceSwapEquation :
    Equation description (Fn.op .witnessSource) SortCode.witness
      witnessSourcePlanLocal (Subtype.mk .witnessSwap rfl) where
  right := witnessSourceSwapRight

def witnessSourceTransEquation :
    Equation description (Fn.op .witnessSource) SortCode.witness
      witnessSourcePlanLocal (Subtype.mk .witnessTrans rfl) where
  right := witnessSourceTransRight

def witnessSourceDefinition : FunctionDefinition description where
  function := Fn.op .witnessSource
  recursiveSort := SortCode.witness
  plan := witnessSourcePlanLocal
  equation
    | (Subtype.mk .witnessEmpty _) => witnessSourceEmptyEquation
    | (Subtype.mk .witnessKeep _) => witnessSourceKeepEquation
    | (Subtype.mk .witnessSwap _) => witnessSourceSwapEquation
    | (Subtype.mk .witnessTrans _) => witnessSourceTransEquation

def strictWitnessSourceKeep :
    witnessSourceDefinition.StrictBody
      (constructor := (Subtype.mk .witnessKeep rfl))
      (witnessSourceCall
        (fieldTerm (params := witnessSourcePlanLocal.parameterSorts)
          .witnessKeep (Fin.mk 1 (by decide)))) := by
  unfold witnessSourceCall
  refine FunctionDefinition.StrictBody.self
    (definition := witnessSourceDefinition)
    (constructor := (Subtype.mk .witnessKeep rfl))
    (arguments := at1
      (fieldTerm (params := witnessSourcePlanLocal.parameterSorts)
        .witnessKeep (Fin.mk 1 (by decide)))) ?_ ?_
  next =>
    intro index
    dsimp only [at1]
    split
    exact FunctionDefinition.StrictBody.var _
  next =>
    exact { index := Fin.mk 1 (by decide), sameSort := rfl, term_eq := rfl }

def strictWitnessSourceSwap :
    witnessSourceDefinition.StrictBody
      (constructor := (Subtype.mk .witnessSwap rfl))
      (witnessSourceCall
        (fieldTerm (params := witnessSourcePlanLocal.parameterSorts)
          .witnessSwap (Fin.mk 2 (by decide)))) := by
  unfold witnessSourceCall
  refine FunctionDefinition.StrictBody.self
    (definition := witnessSourceDefinition)
    (constructor := (Subtype.mk .witnessSwap rfl))
    (arguments := at1
      (fieldTerm (params := witnessSourcePlanLocal.parameterSorts)
        .witnessSwap (Fin.mk 2 (by decide)))) ?_ ?_
  next =>
    intro index
    dsimp only [at1]
    split
    exact FunctionDefinition.StrictBody.var _
  next =>
    exact { index := Fin.mk 2 (by decide), sameSort := rfl, term_eq := rfl }

def strictWitnessSourceTrans :
    witnessSourceDefinition.StrictBody
      (constructor := (Subtype.mk .witnessTrans rfl))
      (witnessSourceCall
        (fieldTerm (params := witnessSourcePlanLocal.parameterSorts)
          .witnessTrans (Fin.mk 1 (by decide)))) := by
  unfold witnessSourceCall
  refine FunctionDefinition.StrictBody.self
    (definition := witnessSourceDefinition)
    (constructor := (Subtype.mk .witnessTrans rfl))
    (arguments := at1
      (fieldTerm (params := witnessSourcePlanLocal.parameterSorts)
        .witnessTrans (Fin.mk 1 (by decide)))) ?_ ?_
  next =>
    intro index
    dsimp only [at1]
    split
    exact FunctionDefinition.StrictBody.var _
  next =>
    exact { index := Fin.mk 1 (by decide), sameSort := rfl, term_eq := rfl }

def witnessSourceStrict : witnessSourceDefinition.StrictDefinition where
  strict
    | (Subtype.mk .witnessEmpty _) => by
        change witnessSourceDefinition.StrictBody
          (constructor := (Subtype.mk .witnessEmpty rfl)) witnessSourceEmptyEquation.right
        proofcheck_strict
    | (Subtype.mk .witnessKeep _) => by
        let tailStrict := strictWitnessSourceKeep
        change witnessSourceDefinition.StrictBody
          (constructor := (Subtype.mk .witnessKeep rfl)) witnessSourceKeepRight
        unfold witnessSourceKeepRight contextConsCall
        proofcheck_strict
    | (Subtype.mk .witnessSwap _) => by
        let tailStrict := strictWitnessSourceSwap
        change witnessSourceDefinition.StrictBody
          (constructor := (Subtype.mk .witnessSwap rfl)) witnessSourceSwapRight
        unfold witnessSourceSwapRight contextConsCall
        proofcheck_strict
    | (Subtype.mk .witnessTrans _) => by
        let leftStrict := strictWitnessSourceTrans
        change witnessSourceDefinition.StrictBody
          (constructor := (Subtype.mk .witnessTrans rfl)) witnessSourceTransRight
        unfold witnessSourceTransRight
        proofcheck_strict

theorem orderedWitnessSourceCall
    {V : List SortCode} (witness : Term signature V .witness)
    (ordered : FunctionDefinition.HelperOrdered definitionRank
      witnessSourceDefinition.function witness) :
    FunctionDefinition.HelperOrdered definitionRank
      witnessSourceDefinition.function (witnessSourceCall witness) := by
  unfold witnessSourceCall
  apply FunctionDefinition.HelperOrdered.self (sort := SortCode.context)
  intro index
  dsimp only [at1]
  split
  exact ordered

def witnessSourceChecked : CheckedDefinition definitionRank witnessSourceDefinition where
  strict := witnessSourceStrict
  ordered
    | (Subtype.mk .witnessEmpty _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .witnessSource) witnessSourceEmptyEquation.right
        proofcheck_ordered
    | (Subtype.mk .witnessKeep _) => by
        let tailOrdered : FunctionDefinition.HelperOrdered definitionRank
            witnessSourceDefinition.function
            (witnessSourceCall
              (fieldTerm (params := witnessSourcePlanLocal.parameterSorts)
                .witnessKeep (Fin.mk 1 (by decide)))) :=
          orderedWitnessSourceCall _ (by proofcheck_ordered)
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .witnessSource) witnessSourceKeepRight
        unfold witnessSourceKeepRight contextConsCall
        proofcheck_ordered
    | (Subtype.mk .witnessSwap _) => by
        let tailOrdered : FunctionDefinition.HelperOrdered definitionRank
            witnessSourceDefinition.function
            (witnessSourceCall
              (fieldTerm (params := witnessSourcePlanLocal.parameterSorts)
                .witnessSwap (Fin.mk 2 (by decide)))) :=
          orderedWitnessSourceCall _ (by proofcheck_ordered)
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .witnessSource) witnessSourceSwapRight
        unfold witnessSourceSwapRight contextConsCall
        proofcheck_ordered
    | (Subtype.mk .witnessTrans _) => by
        let leftOrdered : FunctionDefinition.HelperOrdered definitionRank
            witnessSourceDefinition.function
            (witnessSourceCall
              (fieldTerm (params := witnessSourcePlanLocal.parameterSorts)
                .witnessTrans (Fin.mk 1 (by decide)))) :=
          orderedWitnessSourceCall _ (by proofcheck_ordered)
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .witnessSource) witnessSourceTransRight
        unfold witnessSourceTransRight
        proofcheck_ordered

abbrev witnessTargetPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .witnessTarget) SortCode.witness := witnessTargetPlan

abbrev witnessTargetKeepRight : Term signature
    (constructorFields .witnessKeep ++ witnessTargetPlanLocal.parameterSorts) .context :=
  contextConsCall
    (fieldTerm (params := witnessTargetPlanLocal.parameterSorts)
      .witnessKeep (Fin.mk 0 (by decide)))
    (witnessTargetCall
      (fieldTerm (params := witnessTargetPlanLocal.parameterSorts)
        .witnessKeep (Fin.mk 1 (by decide))))

abbrev witnessTargetSwapRight : Term signature
    (constructorFields .witnessSwap ++ witnessTargetPlanLocal.parameterSorts) .context :=
  contextConsCall
    (fieldTerm (params := witnessTargetPlanLocal.parameterSorts)
      .witnessSwap (Fin.mk 1 (by decide)))
    (contextConsCall
      (fieldTerm (params := witnessTargetPlanLocal.parameterSorts)
        .witnessSwap (Fin.mk 0 (by decide)))
      (witnessTargetCall
        (fieldTerm (params := witnessTargetPlanLocal.parameterSorts)
          .witnessSwap (Fin.mk 2 (by decide)))))

abbrev witnessTargetTransRight : Term signature
    (constructorFields .witnessTrans ++ witnessTargetPlanLocal.parameterSorts) .context :=
  witnessTargetCall
    (fieldTerm (params := witnessTargetPlanLocal.parameterSorts)
      .witnessTrans (Fin.mk 2 (by decide)))

def witnessTargetEmptyEquation :
    Equation description (Fn.op .witnessTarget) SortCode.witness
      witnessTargetPlanLocal (Subtype.mk .witnessEmpty rfl) where
  right := nil

def witnessTargetKeepEquation :
    Equation description (Fn.op .witnessTarget) SortCode.witness
      witnessTargetPlanLocal (Subtype.mk .witnessKeep rfl) where
  right := witnessTargetKeepRight

def witnessTargetSwapEquation :
    Equation description (Fn.op .witnessTarget) SortCode.witness
      witnessTargetPlanLocal (Subtype.mk .witnessSwap rfl) where
  right := witnessTargetSwapRight

def witnessTargetTransEquation :
    Equation description (Fn.op .witnessTarget) SortCode.witness
      witnessTargetPlanLocal (Subtype.mk .witnessTrans rfl) where
  right := witnessTargetTransRight

def witnessTargetDefinition : FunctionDefinition description where
  function := Fn.op .witnessTarget
  recursiveSort := SortCode.witness
  plan := witnessTargetPlanLocal
  equation
    | (Subtype.mk .witnessEmpty _) => witnessTargetEmptyEquation
    | (Subtype.mk .witnessKeep _) => witnessTargetKeepEquation
    | (Subtype.mk .witnessSwap _) => witnessTargetSwapEquation
    | (Subtype.mk .witnessTrans _) => witnessTargetTransEquation

def strictWitnessTargetKeep :
    witnessTargetDefinition.StrictBody
      (constructor := (Subtype.mk .witnessKeep rfl))
      (witnessTargetCall
        (fieldTerm (params := witnessTargetPlanLocal.parameterSorts)
          .witnessKeep (Fin.mk 1 (by decide)))) := by
  unfold witnessTargetCall
  refine FunctionDefinition.StrictBody.self
    (definition := witnessTargetDefinition)
    (constructor := (Subtype.mk .witnessKeep rfl))
    (arguments := at1
      (fieldTerm (params := witnessTargetPlanLocal.parameterSorts)
        .witnessKeep (Fin.mk 1 (by decide)))) ?_ ?_
  next =>
    intro index
    dsimp only [at1]
    split
    exact FunctionDefinition.StrictBody.var _
  next =>
    exact { index := Fin.mk 1 (by decide), sameSort := rfl, term_eq := rfl }

def strictWitnessTargetSwap :
    witnessTargetDefinition.StrictBody
      (constructor := (Subtype.mk .witnessSwap rfl))
      (witnessTargetCall
        (fieldTerm (params := witnessTargetPlanLocal.parameterSorts)
          .witnessSwap (Fin.mk 2 (by decide)))) := by
  unfold witnessTargetCall
  refine FunctionDefinition.StrictBody.self
    (definition := witnessTargetDefinition)
    (constructor := (Subtype.mk .witnessSwap rfl))
    (arguments := at1
      (fieldTerm (params := witnessTargetPlanLocal.parameterSorts)
        .witnessSwap (Fin.mk 2 (by decide)))) ?_ ?_
  next =>
    intro index
    dsimp only [at1]
    split
    exact FunctionDefinition.StrictBody.var _
  next =>
    exact { index := Fin.mk 2 (by decide), sameSort := rfl, term_eq := rfl }

def strictWitnessTargetTrans :
    witnessTargetDefinition.StrictBody
      (constructor := (Subtype.mk .witnessTrans rfl))
      (witnessTargetCall
        (fieldTerm (params := witnessTargetPlanLocal.parameterSorts)
          .witnessTrans (Fin.mk 2 (by decide)))) := by
  unfold witnessTargetCall
  refine FunctionDefinition.StrictBody.self
    (definition := witnessTargetDefinition)
    (constructor := (Subtype.mk .witnessTrans rfl))
    (arguments := at1
      (fieldTerm (params := witnessTargetPlanLocal.parameterSorts)
        .witnessTrans (Fin.mk 2 (by decide)))) ?_ ?_
  next =>
    intro index
    dsimp only [at1]
    split
    exact FunctionDefinition.StrictBody.var _
  next =>
    exact { index := Fin.mk 2 (by decide), sameSort := rfl, term_eq := rfl }

def witnessTargetStrict : witnessTargetDefinition.StrictDefinition where
  strict
    | (Subtype.mk .witnessEmpty _) => by
        change witnessTargetDefinition.StrictBody
          (constructor := (Subtype.mk .witnessEmpty rfl)) witnessTargetEmptyEquation.right
        proofcheck_strict
    | (Subtype.mk .witnessKeep _) => by
        let tailStrict := strictWitnessTargetKeep
        change witnessTargetDefinition.StrictBody
          (constructor := (Subtype.mk .witnessKeep rfl)) witnessTargetKeepRight
        unfold witnessTargetKeepRight contextConsCall
        proofcheck_strict
    | (Subtype.mk .witnessSwap _) => by
        let tailStrict := strictWitnessTargetSwap
        change witnessTargetDefinition.StrictBody
          (constructor := (Subtype.mk .witnessSwap rfl)) witnessTargetSwapRight
        unfold witnessTargetSwapRight contextConsCall
        proofcheck_strict
    | (Subtype.mk .witnessTrans _) => by
        let rightStrict := strictWitnessTargetTrans
        change witnessTargetDefinition.StrictBody
          (constructor := (Subtype.mk .witnessTrans rfl)) witnessTargetTransRight
        unfold witnessTargetTransRight
        proofcheck_strict

theorem orderedWitnessTargetCall
    {V : List SortCode} (witness : Term signature V .witness)
    (ordered : FunctionDefinition.HelperOrdered definitionRank
      witnessTargetDefinition.function witness) :
    FunctionDefinition.HelperOrdered definitionRank
      witnessTargetDefinition.function (witnessTargetCall witness) := by
  unfold witnessTargetCall
  apply FunctionDefinition.HelperOrdered.self (sort := SortCode.context)
  intro index
  dsimp only [at1]
  split
  exact ordered

def witnessTargetChecked : CheckedDefinition definitionRank witnessTargetDefinition where
  strict := witnessTargetStrict
  ordered
    | (Subtype.mk .witnessEmpty _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .witnessTarget) witnessTargetEmptyEquation.right
        proofcheck_ordered
    | (Subtype.mk .witnessKeep _) => by
        let tailOrdered : FunctionDefinition.HelperOrdered definitionRank
            witnessTargetDefinition.function
            (witnessTargetCall
              (fieldTerm (params := witnessTargetPlanLocal.parameterSorts)
                .witnessKeep (Fin.mk 1 (by decide)))) :=
          orderedWitnessTargetCall _ (by proofcheck_ordered)
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .witnessTarget) witnessTargetKeepRight
        unfold witnessTargetKeepRight contextConsCall
        proofcheck_ordered
    | (Subtype.mk .witnessSwap _) => by
        let tailOrdered : FunctionDefinition.HelperOrdered definitionRank
            witnessTargetDefinition.function
            (witnessTargetCall
              (fieldTerm (params := witnessTargetPlanLocal.parameterSorts)
                .witnessSwap (Fin.mk 2 (by decide)))) :=
          orderedWitnessTargetCall _ (by proofcheck_ordered)
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .witnessTarget) witnessTargetSwapRight
        unfold witnessTargetSwapRight contextConsCall
        proofcheck_ordered
    | (Subtype.mk .witnessTrans _) => by
        let rightOrdered : FunctionDefinition.HelperOrdered definitionRank
            witnessTargetDefinition.function
            (witnessTargetCall
              (fieldTerm (params := witnessTargetPlanLocal.parameterSorts)
                .witnessTrans (Fin.mk 2 (by decide)))) :=
          orderedWitnessTargetCall _ (by proofcheck_ordered)
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .witnessTarget) witnessTargetTransRight
        unfold witnessTargetTransRight
        proofcheck_ordered

abbrev witnessCheckPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .witnessCheck) SortCode.witness := witnessCheckPlan

abbrev witnessCheckKeepRight : Term signature
    (constructorFields .witnessKeep ++ witnessCheckPlanLocal.parameterSorts) .verdict :=
  witnessCheckCall
    (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
      .witnessKeep (Fin.mk 1 (by decide)))

abbrev witnessCheckSwapRight : Term signature
    (constructorFields .witnessSwap ++ witnessCheckPlanLocal.parameterSorts) .verdict :=
  witnessCheckCall
    (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
      .witnessSwap (Fin.mk 2 (by decide)))

abbrev witnessCheckTransRight : Term signature
    (constructorFields .witnessTrans ++ witnessCheckPlanLocal.parameterSorts) .verdict :=
  verdictAndCall
    (witnessCheckCall
      (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
        .witnessTrans (Fin.mk 1 (by decide))))
    (verdictAndCall
      (witnessCheckCall
        (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
          .witnessTrans (Fin.mk 2 (by decide))))
      (verdictAndCall
        (contextEqualCall
          (witnessTargetCall
            (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
              .witnessTrans (Fin.mk 1 (by decide))))
          (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
            .witnessTrans (Fin.mk 0 (by decide))))
        (contextEqualCall
          (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
            .witnessTrans (Fin.mk 0 (by decide)))
          (witnessSourceCall
            (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
              .witnessTrans (Fin.mk 2 (by decide)))))))

def witnessCheckEmptyEquation :
    Equation description (Fn.op .witnessCheck) SortCode.witness
      witnessCheckPlanLocal (Subtype.mk .witnessEmpty rfl) where
  right := verdictTrue

def witnessCheckKeepEquation :
    Equation description (Fn.op .witnessCheck) SortCode.witness
      witnessCheckPlanLocal (Subtype.mk .witnessKeep rfl) where
  right := witnessCheckKeepRight

def witnessCheckSwapEquation :
    Equation description (Fn.op .witnessCheck) SortCode.witness
      witnessCheckPlanLocal (Subtype.mk .witnessSwap rfl) where
  right := witnessCheckSwapRight

def witnessCheckTransEquation :
    Equation description (Fn.op .witnessCheck) SortCode.witness
      witnessCheckPlanLocal (Subtype.mk .witnessTrans rfl) where
  right := witnessCheckTransRight

def witnessCheckDefinition : FunctionDefinition description where
  function := Fn.op .witnessCheck
  recursiveSort := SortCode.witness
  plan := witnessCheckPlanLocal
  equation
    | (Subtype.mk .witnessEmpty _) => witnessCheckEmptyEquation
    | (Subtype.mk .witnessKeep _) => witnessCheckKeepEquation
    | (Subtype.mk .witnessSwap _) => witnessCheckSwapEquation
    | (Subtype.mk .witnessTrans _) => witnessCheckTransEquation

def strictWitnessCheckKeep :
    witnessCheckDefinition.StrictBody
      (constructor := (Subtype.mk .witnessKeep rfl))
      (witnessCheckCall
        (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
          .witnessKeep (Fin.mk 1 (by decide)))) := by
  unfold witnessCheckCall
  refine FunctionDefinition.StrictBody.self
    (definition := witnessCheckDefinition)
    (constructor := (Subtype.mk .witnessKeep rfl))
    (arguments := at1
      (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
        .witnessKeep (Fin.mk 1 (by decide)))) ?_ ?_
  next =>
    intro index
    dsimp only [at1]
    split
    exact FunctionDefinition.StrictBody.var _
  next =>
    exact { index := Fin.mk 1 (by decide), sameSort := rfl, term_eq := rfl }

def strictWitnessCheckSwap :
    witnessCheckDefinition.StrictBody
      (constructor := (Subtype.mk .witnessSwap rfl))
      (witnessCheckCall
        (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
          .witnessSwap (Fin.mk 2 (by decide)))) := by
  unfold witnessCheckCall
  refine FunctionDefinition.StrictBody.self
    (definition := witnessCheckDefinition)
    (constructor := (Subtype.mk .witnessSwap rfl))
    (arguments := at1
      (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
        .witnessSwap (Fin.mk 2 (by decide)))) ?_ ?_
  next =>
    intro index
    dsimp only [at1]
    split
    exact FunctionDefinition.StrictBody.var _
  next =>
    exact { index := Fin.mk 2 (by decide), sameSort := rfl, term_eq := rfl }

def strictWitnessCheckTransLeft :
    witnessCheckDefinition.StrictBody
      (constructor := (Subtype.mk .witnessTrans rfl))
      (witnessCheckCall
        (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
          .witnessTrans (Fin.mk 1 (by decide)))) := by
  unfold witnessCheckCall
  refine FunctionDefinition.StrictBody.self
    (definition := witnessCheckDefinition)
    (constructor := (Subtype.mk .witnessTrans rfl))
    (arguments := at1
      (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
        .witnessTrans (Fin.mk 1 (by decide)))) ?_ ?_
  next =>
    intro index
    dsimp only [at1]
    split
    exact FunctionDefinition.StrictBody.var _
  next =>
    exact { index := Fin.mk 1 (by decide), sameSort := rfl, term_eq := rfl }

def strictWitnessCheckTransRight :
    witnessCheckDefinition.StrictBody
      (constructor := (Subtype.mk .witnessTrans rfl))
      (witnessCheckCall
        (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
          .witnessTrans (Fin.mk 2 (by decide)))) := by
  unfold witnessCheckCall
  refine FunctionDefinition.StrictBody.self
    (definition := witnessCheckDefinition)
    (constructor := (Subtype.mk .witnessTrans rfl))
    (arguments := at1
      (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
        .witnessTrans (Fin.mk 2 (by decide)))) ?_ ?_
  next =>
    intro index
    dsimp only [at1]
    split
    exact FunctionDefinition.StrictBody.var _
  next =>
    exact { index := Fin.mk 2 (by decide), sameSort := rfl, term_eq := rfl }

def witnessCheckStrict : witnessCheckDefinition.StrictDefinition where
  strict
    | (Subtype.mk .witnessEmpty _) => by
        change witnessCheckDefinition.StrictBody
          (constructor := (Subtype.mk .witnessEmpty rfl)) witnessCheckEmptyEquation.right
        proofcheck_strict
    | (Subtype.mk .witnessKeep _) => by
        let tailStrict := strictWitnessCheckKeep
        change witnessCheckDefinition.StrictBody
          (constructor := (Subtype.mk .witnessKeep rfl)) witnessCheckKeepRight
        unfold witnessCheckKeepRight
        proofcheck_strict
    | (Subtype.mk .witnessSwap _) => by
        let tailStrict := strictWitnessCheckSwap
        change witnessCheckDefinition.StrictBody
          (constructor := (Subtype.mk .witnessSwap rfl)) witnessCheckSwapRight
        unfold witnessCheckSwapRight
        proofcheck_strict
    | (Subtype.mk .witnessTrans _) => by
        let leftStrict := strictWitnessCheckTransLeft
        let rightStrict := strictWitnessCheckTransRight
        change witnessCheckDefinition.StrictBody
          (constructor := (Subtype.mk .witnessTrans rfl)) witnessCheckTransRight
        unfold witnessCheckTransRight verdictAndCall contextEqualCall
          witnessTargetCall witnessSourceCall
        proofcheck_strict

theorem orderedWitnessCheckCall
    {V : List SortCode} (witness : Term signature V .witness)
    (ordered : FunctionDefinition.HelperOrdered definitionRank
      witnessCheckDefinition.function witness) :
    FunctionDefinition.HelperOrdered definitionRank
      witnessCheckDefinition.function (witnessCheckCall witness) := by
  unfold witnessCheckCall
  apply FunctionDefinition.HelperOrdered.self (sort := SortCode.verdict)
  intro index
  dsimp only [at1]
  split
  exact ordered

def witnessCheckChecked : CheckedDefinition definitionRank witnessCheckDefinition where
  strict := witnessCheckStrict
  ordered
    | (Subtype.mk .witnessEmpty _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .witnessCheck) witnessCheckEmptyEquation.right
        proofcheck_ordered
    | (Subtype.mk .witnessKeep _) => by
        let tailOrdered : FunctionDefinition.HelperOrdered definitionRank
            witnessCheckDefinition.function
            (witnessCheckCall
              (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
                .witnessKeep (Fin.mk 1 (by decide)))) :=
          orderedWitnessCheckCall _ (by proofcheck_ordered)
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .witnessCheck) witnessCheckKeepRight
        proofcheck_ordered
    | (Subtype.mk .witnessSwap _) => by
        let tailOrdered : FunctionDefinition.HelperOrdered definitionRank
            witnessCheckDefinition.function
            (witnessCheckCall
              (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
                .witnessSwap (Fin.mk 2 (by decide)))) :=
          orderedWitnessCheckCall _ (by proofcheck_ordered)
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .witnessCheck) witnessCheckSwapRight
        proofcheck_ordered
    | (Subtype.mk .witnessTrans _) => by
        let leftOrdered : FunctionDefinition.HelperOrdered definitionRank
            witnessCheckDefinition.function
            (witnessCheckCall
              (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
                .witnessTrans (Fin.mk 1 (by decide)))) :=
          orderedWitnessCheckCall _ (by proofcheck_ordered)
        let rightOrdered : FunctionDefinition.HelperOrdered definitionRank
            witnessCheckDefinition.function
            (witnessCheckCall
              (fieldTerm (params := witnessCheckPlanLocal.parameterSorts)
                .witnessTrans (Fin.mk 2 (by decide)))) :=
          orderedWitnessCheckCall _ (by proofcheck_ordered)
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .witnessCheck) witnessCheckTransRight
        unfold witnessCheckTransRight verdictAndCall contextEqualCall
          witnessTargetCall witnessSourceCall
        proofcheck_ordered

abbrev proofCheckPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .proofCheck) SortCode.proof := proofCheckPlan

abbrev proofCheckIdentityRight : Term signature
    (constructorFields .proofIdentity ++ proofCheckPlanLocal.parameterSorts) .verdict :=
  contextEqualCall
    (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
      .proofIdentity (Fin.mk 1 (by decide)))
    (contextConsCall
      (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
        .proofIdentity (Fin.mk 2 (by decide)))
      nil)

abbrev proofCheckExchangeRight : Term signature
    (constructorFields .proofExchange ++ proofCheckPlanLocal.parameterSorts) .verdict :=
  verdictAndCall
    (proofCheckCall
      (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
        .proofExchange (Fin.mk 3 (by decide))))
    (verdictAndCall
      (modeEqualCall
        (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
          .proofExchange (Fin.mk 0 (by decide)))
        (proofModeCall
          (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
            .proofExchange (Fin.mk 3 (by decide)))))
      (verdictAndCall
        (formulaEqualCall
          (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
            .proofExchange (Fin.mk 2 (by decide)))
          (proofFormulaCall
            (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
              .proofExchange (Fin.mk 3 (by decide)))))
        (verdictAndCall
          (witnessCheckCall
            (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
              .proofExchange (Fin.mk 4 (by decide))))
          (verdictAndCall
            (contextEqualCall
              (proofContextCall
                (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
                  .proofExchange (Fin.mk 3 (by decide))))
              (witnessSourceCall
                (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
                  .proofExchange (Fin.mk 4 (by decide)))))
            (contextEqualCall
              (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
                .proofExchange (Fin.mk 1 (by decide)))
              (witnessTargetCall
                (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
                  .proofExchange (Fin.mk 4 (by decide)))))))))

abbrev proofCheckTensorRight : Term signature
    (constructorFields .proofTensorRight ++ proofCheckPlanLocal.parameterSorts) .verdict :=
  verdictAndCall
    (proofCheckCall
      (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
        .proofTensorRight (Fin.mk 3 (by decide))))
    (verdictAndCall
      (proofCheckCall
        (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
          .proofTensorRight (Fin.mk 4 (by decide))))
      (verdictAndCall
        (modeEqualCall
          (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
            .proofTensorRight (Fin.mk 0 (by decide)))
          (proofModeCall
            (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
              .proofTensorRight (Fin.mk 3 (by decide)))))
        (verdictAndCall
          (modeEqualCall
            (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
              .proofTensorRight (Fin.mk 0 (by decide)))
            (proofModeCall
              (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
                .proofTensorRight (Fin.mk 4 (by decide)))))
          (verdictAndCall
            (formulaEqualCall
              (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
                .proofTensorRight (Fin.mk 2 (by decide)))
              (formulaTensorCall
                (proofFormulaCall
                  (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
                    .proofTensorRight (Fin.mk 3 (by decide))))
                (proofFormulaCall
                  (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
                    .proofTensorRight (Fin.mk 4 (by decide))))))
            (contextEqualCall
              (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
                .proofTensorRight (Fin.mk 1 (by decide)))
              (contextAppendCall
                (proofContextCall
                  (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
                    .proofTensorRight (Fin.mk 3 (by decide))))
                (proofContextCall
                  (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
                    .proofTensorRight (Fin.mk 4 (by decide))))))))))

def proofCheckIdentityEquation :
    Equation description (Fn.op .proofCheck) SortCode.proof
      proofCheckPlanLocal (Subtype.mk .proofIdentity rfl) where
  right := proofCheckIdentityRight

def proofCheckExchangeEquation :
    Equation description (Fn.op .proofCheck) SortCode.proof
      proofCheckPlanLocal (Subtype.mk .proofExchange rfl) where
  right := proofCheckExchangeRight

def proofCheckTensorRightEquation :
    Equation description (Fn.op .proofCheck) SortCode.proof
      proofCheckPlanLocal (Subtype.mk .proofTensorRight rfl) where
  right := proofCheckTensorRight

def proofCheckMalformedEquation :
    Equation description (Fn.op .proofCheck) SortCode.proof
      proofCheckPlanLocal (Subtype.mk .proofMalformed rfl) where
  right := verdictFalse

def proofCheckDefinition : FunctionDefinition description where
  function := Fn.op .proofCheck
  recursiveSort := SortCode.proof
  plan := proofCheckPlanLocal
  equation
    | (Subtype.mk .proofIdentity _) => proofCheckIdentityEquation
    | (Subtype.mk .proofExchange _) => proofCheckExchangeEquation
    | (Subtype.mk .proofTensorRight _) => proofCheckTensorRightEquation
    | (Subtype.mk .proofMalformed _) => proofCheckMalformedEquation

def strictProofCheckExchangeChild :
    proofCheckDefinition.StrictBody
      (constructor := (Subtype.mk .proofExchange rfl))
      (proofCheckCall
        (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
          .proofExchange (Fin.mk 3 (by decide)))) := by
  unfold proofCheckCall
  refine FunctionDefinition.StrictBody.self
    (definition := proofCheckDefinition)
    (constructor := (Subtype.mk .proofExchange rfl))
    (arguments := at1
      (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
        .proofExchange (Fin.mk 3 (by decide)))) ?_ ?_
  next =>
    intro index
    dsimp only [at1]
    split
    exact FunctionDefinition.StrictBody.var _
  next =>
    exact { index := Fin.mk 3 (by decide), sameSort := rfl, term_eq := rfl }

def strictProofCheckTensorLeft :
    proofCheckDefinition.StrictBody
      (constructor := (Subtype.mk .proofTensorRight rfl))
      (proofCheckCall
        (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
          .proofTensorRight (Fin.mk 3 (by decide)))) := by
  unfold proofCheckCall
  refine FunctionDefinition.StrictBody.self
    (definition := proofCheckDefinition)
    (constructor := (Subtype.mk .proofTensorRight rfl))
    (arguments := at1
      (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
        .proofTensorRight (Fin.mk 3 (by decide)))) ?_ ?_
  next =>
    intro index
    dsimp only [at1]
    split
    exact FunctionDefinition.StrictBody.var _
  next =>
    exact { index := Fin.mk 3 (by decide), sameSort := rfl, term_eq := rfl }

def strictProofCheckTensorRightChild :
    proofCheckDefinition.StrictBody
      (constructor := (Subtype.mk .proofTensorRight rfl))
      (proofCheckCall
        (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
          .proofTensorRight (Fin.mk 4 (by decide)))) := by
  unfold proofCheckCall
  refine FunctionDefinition.StrictBody.self
    (definition := proofCheckDefinition)
    (constructor := (Subtype.mk .proofTensorRight rfl))
    (arguments := at1
      (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
        .proofTensorRight (Fin.mk 4 (by decide)))) ?_ ?_
  next =>
    intro index
    dsimp only [at1]
    split
    exact FunctionDefinition.StrictBody.var _
  next =>
    exact { index := Fin.mk 4 (by decide), sameSort := rfl, term_eq := rfl }

def proofCheckStrict : proofCheckDefinition.StrictDefinition where
  strict
    | (Subtype.mk .proofIdentity _) => by
        change proofCheckDefinition.StrictBody
          (constructor := (Subtype.mk .proofIdentity rfl)) proofCheckIdentityRight
        unfold proofCheckIdentityRight contextEqualCall contextConsCall
        proofcheck_strict
    | (Subtype.mk .proofExchange _) => by
        let childStrict := strictProofCheckExchangeChild
        change proofCheckDefinition.StrictBody
          (constructor := (Subtype.mk .proofExchange rfl)) proofCheckExchangeRight
        unfold proofCheckExchangeRight verdictAndCall proofCheckCall modeEqualCall
          proofModeCall formulaEqualCall proofFormulaCall witnessCheckCall
          contextEqualCall proofContextCall witnessSourceCall witnessTargetCall
        proofcheck_strict
    | (Subtype.mk .proofTensorRight _) => by
        let leftStrict := strictProofCheckTensorLeft
        let rightStrict := strictProofCheckTensorRightChild
        change proofCheckDefinition.StrictBody
          (constructor := (Subtype.mk .proofTensorRight rfl)) proofCheckTensorRight
        unfold proofCheckTensorRight verdictAndCall proofCheckCall modeEqualCall
          proofModeCall formulaEqualCall formulaTensorCall proofFormulaCall
          contextEqualCall contextAppendCall proofContextCall
        proofcheck_strict
    | (Subtype.mk .proofMalformed _) => by
        change proofCheckDefinition.StrictBody
          (constructor := (Subtype.mk .proofMalformed rfl)) verdictFalse
        proofcheck_strict

theorem orderedProofCheckCall
    {V : List SortCode} (proof : Term signature V .proof)
    (ordered : FunctionDefinition.HelperOrdered definitionRank
      proofCheckDefinition.function proof) :
    FunctionDefinition.HelperOrdered definitionRank
      proofCheckDefinition.function (proofCheckCall proof) := by
  unfold proofCheckCall
  apply FunctionDefinition.HelperOrdered.self (sort := SortCode.verdict)
  intro index
  dsimp only [at1]
  split
  exact ordered

def proofCheckChecked : CheckedDefinition definitionRank proofCheckDefinition where
  strict := proofCheckStrict
  ordered
    | (Subtype.mk .proofIdentity _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .proofCheck) proofCheckIdentityRight
        unfold proofCheckIdentityRight contextEqualCall contextConsCall
        proofcheck_ordered
    | (Subtype.mk .proofExchange _) => by
        let childOrdered : FunctionDefinition.HelperOrdered definitionRank
            proofCheckDefinition.function
            (proofCheckCall
              (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
                .proofExchange (Fin.mk 3 (by decide)))) :=
          orderedProofCheckCall _ (by proofcheck_ordered)
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .proofCheck) proofCheckExchangeRight
        unfold proofCheckExchangeRight verdictAndCall proofCheckCall modeEqualCall
          proofModeCall formulaEqualCall proofFormulaCall witnessCheckCall
          contextEqualCall proofContextCall witnessSourceCall witnessTargetCall
        proofcheck_ordered
    | (Subtype.mk .proofTensorRight _) => by
        let leftOrdered : FunctionDefinition.HelperOrdered definitionRank
            proofCheckDefinition.function
            (proofCheckCall
              (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
                .proofTensorRight (Fin.mk 3 (by decide)))) :=
          orderedProofCheckCall _ (by proofcheck_ordered)
        let rightOrdered : FunctionDefinition.HelperOrdered definitionRank
            proofCheckDefinition.function
            (proofCheckCall
              (fieldTerm (params := proofCheckPlanLocal.parameterSorts)
                .proofTensorRight (Fin.mk 4 (by decide)))) :=
          orderedProofCheckCall _ (by proofcheck_ordered)
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .proofCheck) proofCheckTensorRight
        unfold proofCheckTensorRight verdictAndCall proofCheckCall modeEqualCall
          proofModeCall formulaEqualCall formulaTensorCall proofFormulaCall
          contextEqualCall contextAppendCall proofContextCall
        proofcheck_ordered
    | (Subtype.mk .proofMalformed _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .proofCheck) verdictFalse
        proofcheck_ordered

abbrev proofHeightPlanLocal : ArgumentPlan (signature := signature)
    (Fn.op .proofHeight) SortCode.proof := proofHeightPlan

abbrev proofHeightLeafRight : Term signature
    (constructorFields .proofIdentity ++ proofHeightPlanLocal.parameterSorts) .label :=
  labelSucc labelZero

abbrev proofHeightExchangeRight : Term signature
    (constructorFields .proofExchange ++ proofHeightPlanLocal.parameterSorts) .label :=
  labelSucc
    (proofHeightCall
      (fieldTerm (params := proofHeightPlanLocal.parameterSorts)
        .proofExchange (Fin.mk 3 (by decide))))

abbrev proofHeightTensorRight : Term signature
    (constructorFields .proofTensorRight ++ proofHeightPlanLocal.parameterSorts) .label :=
  labelSucc
    (labelMaxCall
      (proofHeightCall
        (fieldTerm (params := proofHeightPlanLocal.parameterSorts)
          .proofTensorRight (Fin.mk 3 (by decide))))
      (proofHeightCall
        (fieldTerm (params := proofHeightPlanLocal.parameterSorts)
          .proofTensorRight (Fin.mk 4 (by decide)))))

def proofHeightIdentityEquation :
    Equation description (Fn.op .proofHeight) SortCode.proof
      proofHeightPlanLocal (Subtype.mk .proofIdentity rfl) where
  right := proofHeightLeafRight

def proofHeightExchangeEquation :
    Equation description (Fn.op .proofHeight) SortCode.proof
      proofHeightPlanLocal (Subtype.mk .proofExchange rfl) where
  right := proofHeightExchangeRight

def proofHeightTensorRightEquation :
    Equation description (Fn.op .proofHeight) SortCode.proof
      proofHeightPlanLocal (Subtype.mk .proofTensorRight rfl) where
  right := proofHeightTensorRight

def proofHeightMalformedEquation :
    Equation description (Fn.op .proofHeight) SortCode.proof
      proofHeightPlanLocal (Subtype.mk .proofMalformed rfl) where
  right := proofHeightLeafRight

def proofHeightDefinition : FunctionDefinition description where
  function := Fn.op .proofHeight
  recursiveSort := SortCode.proof
  plan := proofHeightPlanLocal
  equation
    | (Subtype.mk .proofIdentity _) => proofHeightIdentityEquation
    | (Subtype.mk .proofExchange _) => proofHeightExchangeEquation
    | (Subtype.mk .proofTensorRight _) => proofHeightTensorRightEquation
    | (Subtype.mk .proofMalformed _) => proofHeightMalformedEquation

def strictProofHeightExchange :
    proofHeightDefinition.StrictBody
      (constructor := (Subtype.mk .proofExchange rfl))
      (proofHeightCall
        (fieldTerm (params := proofHeightPlanLocal.parameterSorts)
          .proofExchange (Fin.mk 3 (by decide)))) := by
  unfold proofHeightCall
  refine FunctionDefinition.StrictBody.self
    (definition := proofHeightDefinition)
    (constructor := (Subtype.mk .proofExchange rfl))
    (arguments := at1
      (fieldTerm (params := proofHeightPlanLocal.parameterSorts)
        .proofExchange (Fin.mk 3 (by decide)))) ?_ ?_
  next =>
    intro index
    dsimp only [at1]
    split
    exact FunctionDefinition.StrictBody.var _
  next =>
    exact { index := Fin.mk 3 (by decide), sameSort := rfl, term_eq := rfl }

def strictProofHeightTensorLeft :
    proofHeightDefinition.StrictBody
      (constructor := (Subtype.mk .proofTensorRight rfl))
      (proofHeightCall
        (fieldTerm (params := proofHeightPlanLocal.parameterSorts)
          .proofTensorRight (Fin.mk 3 (by decide)))) := by
  unfold proofHeightCall
  refine FunctionDefinition.StrictBody.self
    (definition := proofHeightDefinition)
    (constructor := (Subtype.mk .proofTensorRight rfl))
    (arguments := at1
      (fieldTerm (params := proofHeightPlanLocal.parameterSorts)
        .proofTensorRight (Fin.mk 3 (by decide)))) ?_ ?_
  next =>
    intro index
    dsimp only [at1]
    split
    exact FunctionDefinition.StrictBody.var _
  next =>
    exact { index := Fin.mk 3 (by decide), sameSort := rfl, term_eq := rfl }

def strictProofHeightTensorRightChild :
    proofHeightDefinition.StrictBody
      (constructor := (Subtype.mk .proofTensorRight rfl))
      (proofHeightCall
        (fieldTerm (params := proofHeightPlanLocal.parameterSorts)
          .proofTensorRight (Fin.mk 4 (by decide)))) := by
  unfold proofHeightCall
  refine FunctionDefinition.StrictBody.self
    (definition := proofHeightDefinition)
    (constructor := (Subtype.mk .proofTensorRight rfl))
    (arguments := at1
      (fieldTerm (params := proofHeightPlanLocal.parameterSorts)
        .proofTensorRight (Fin.mk 4 (by decide)))) ?_ ?_
  next =>
    intro index
    dsimp only [at1]
    split
    exact FunctionDefinition.StrictBody.var _
  next =>
    exact { index := Fin.mk 4 (by decide), sameSort := rfl, term_eq := rfl }

def proofHeightStrict : proofHeightDefinition.StrictDefinition where
  strict
    | (Subtype.mk .proofIdentity _) => by
        change proofHeightDefinition.StrictBody
          (constructor := (Subtype.mk .proofIdentity rfl)) proofHeightIdentityEquation.right
        proofcheck_strict
    | (Subtype.mk .proofExchange _) => by
        let childStrict := strictProofHeightExchange
        change proofHeightDefinition.StrictBody
          (constructor := (Subtype.mk .proofExchange rfl)) proofHeightExchangeRight
        unfold proofHeightExchangeRight proofHeightCall
        proofcheck_strict
    | (Subtype.mk .proofTensorRight _) => by
        let leftStrict := strictProofHeightTensorLeft
        let rightStrict := strictProofHeightTensorRightChild
        change proofHeightDefinition.StrictBody
          (constructor := (Subtype.mk .proofTensorRight rfl)) proofHeightTensorRight
        unfold proofHeightTensorRight proofHeightCall labelMaxCall
        proofcheck_strict
    | (Subtype.mk .proofMalformed _) => by
        change proofHeightDefinition.StrictBody
          (constructor := (Subtype.mk .proofMalformed rfl)) proofHeightMalformedEquation.right
        proofcheck_strict

theorem orderedProofHeightCall
    {V : List SortCode} (proof : Term signature V .proof)
    (ordered : FunctionDefinition.HelperOrdered definitionRank
      proofHeightDefinition.function proof) :
    FunctionDefinition.HelperOrdered definitionRank
      proofHeightDefinition.function (proofHeightCall proof) := by
  unfold proofHeightCall
  apply FunctionDefinition.HelperOrdered.self (sort := SortCode.label)
  intro index
  dsimp only [at1]
  split
  exact ordered

def proofHeightChecked : CheckedDefinition definitionRank proofHeightDefinition where
  strict := proofHeightStrict
  ordered
    | (Subtype.mk .proofIdentity _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .proofHeight) proofHeightIdentityEquation.right
        proofcheck_ordered
    | (Subtype.mk .proofExchange _) => by
        let childOrdered : FunctionDefinition.HelperOrdered definitionRank
            proofHeightDefinition.function
            (proofHeightCall
              (fieldTerm (params := proofHeightPlanLocal.parameterSorts)
                .proofExchange (Fin.mk 3 (by decide)))) :=
          orderedProofHeightCall _ (by proofcheck_ordered)
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .proofHeight) proofHeightExchangeRight
        unfold proofHeightExchangeRight proofHeightCall
        proofcheck_ordered
    | (Subtype.mk .proofTensorRight _) => by
        let leftOrdered : FunctionDefinition.HelperOrdered definitionRank
            proofHeightDefinition.function
            (proofHeightCall
              (fieldTerm (params := proofHeightPlanLocal.parameterSorts)
                .proofTensorRight (Fin.mk 3 (by decide)))) :=
          orderedProofHeightCall _ (by proofcheck_ordered)
        let rightOrdered : FunctionDefinition.HelperOrdered definitionRank
            proofHeightDefinition.function
            (proofHeightCall
              (fieldTerm (params := proofHeightPlanLocal.parameterSorts)
                .proofTensorRight (Fin.mk 4 (by decide)))) :=
          orderedProofHeightCall _ (by proofcheck_ordered)
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .proofHeight) proofHeightTensorRight
        unfold proofHeightTensorRight proofHeightCall labelMaxCall
        proofcheck_ordered
    | (Subtype.mk .proofMalformed _) => by
        change FunctionDefinition.HelperOrdered definitionRank
          (Fn.op .proofHeight) proofHeightMalformedEquation.right
        proofcheck_ordered

end Logic.Reasoning.Specification.Propositional.ProofCheck
