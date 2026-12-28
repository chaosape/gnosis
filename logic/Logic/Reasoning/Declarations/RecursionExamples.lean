import Logic.Reasoning.Declarations.RecursionTheory

/-! Concrete generated natural numbers and checked recursive addition.
This is the first R12 evaluator example. The addition function has two
arguments, with the first selected for structural recursion and the second
retained as a static parameter. -/

namespace Logic.Reasoning.RecursionExamples

open Logic.Reasoning

inductive ValueSort where
  | number
  deriving DecidableEq

inductive Symbol where
  | zero
  | successor
  | addition
  deriving DecidableEq

def functionId : Symbol -> Nat
  | .zero => 0
  | .successor => 1
  | .addition => 2

theorem functionId_injective : forall {left right : Symbol},
    functionId left = functionId right -> left = right := by
  intro left right equal
  cases left <;> cases right <;> simp [functionId] at equal
  all_goals rfl

def functionRank : Symbol -> Nat
  | .zero => 0
  | .successor => 0
  | .addition => 1

abbrev additionArgumentSorts : List ValueSort :=
  [ValueSort.number, ValueSort.number]

abbrev signature : Signature ValueSort where
  Function := Symbol
  Relation := Empty
  functionId := functionId
  relationId := fun relation => nomatch relation
  functionArguments
    | .zero => []
    | .successor => [.number]
    | .addition => additionArgumentSorts
  functionResult := fun _ => .number
  relationArguments := fun relation => nomatch relation
  functionId_injective := functionId_injective
  relationId_injective := by
    intro relation left right
    cases relation

inductive Constructor where
  | zero
  | successor
  deriving DecidableEq

abbrev constructorFunction : Constructor -> Symbol
  | .zero => .zero
  | .successor => .successor

theorem constructorFunction_injective : forall {left right : Constructor},
    constructorFunction left = constructorFunction right -> left = right := by
  intro left right equal
  cases left <;> cases right <;> simp [constructorFunction] at equal
  all_goals rfl

abbrev description : DataDescription ValueSort signature where
  Constructor := Constructor
  function := constructorFunction
  function_injective := constructorFunction_injective

abbrev Code := Data.Tree description.grammar ValueSort.number

abbrev zeroConstructor : description.ConstructorAt ValueSort.number :=
  { val := .zero, property := rfl }

abbrev successorConstructor : description.ConstructorAt ValueSort.number :=
  { val := .successor, property := rfl }

abbrev zero : Code :=
  Data.Tree.node zeroConstructor (fun index => nomatch index)

abbrev successor (previous : Code) : Code :=
  Data.Tree.node successorConstructor
    (fun index => Fin.cases previous
      (fun remaining => nomatch remaining) index)

def one : Code := successor zero

def two : Code := successor one

def three : Code := successor two

/-- Addition recurses on its first argument and keeps its second argument
as the sole static parameter. -/
abbrev additionParameterSorts : List ValueSort := [ValueSort.number]

theorem additionArity :
    (signature.functionArguments Symbol.addition).length = 2 := rfl

def firstAdditionArgument :
    Fin (signature.functionArguments Symbol.addition).length :=
  Fin.mk 0 (by rw [additionArity]; decide)

def secondAdditionArgument :
    Fin (signature.functionArguments Symbol.addition).length :=
  Fin.mk 1 (by rw [additionArity]; decide)

def additionRole (index :
    Fin (signature.functionArguments Symbol.addition).length) :
    Option (Fin additionParameterSorts.length) :=
  if index = secondAdditionArgument then some 0 else none

abbrev additionPlan : ArgumentPlan (signature := signature)
    Symbol.addition ValueSort.number where
  parameterSorts := additionParameterSorts
  recursiveArgument := firstAdditionArgument
  recursive_sort := by
    simp [firstAdditionArgument]
  role := additionRole
  role_recursive := rfl
  role_other_none := by
    intro index selected
    have indexBound : index.val < 2 := by
      simp
    have notSecond : Ne index secondAdditionArgument := by
      intro equal
      simp [additionRole, equal] at selected
    have valueZero : index.val = 0 := by
      have valueNotOne : Ne index.val 1 := by
        intro valueOne
        apply notSecond
        apply Fin.ext
        simp [secondAdditionArgument, valueOne]
      omega
    apply Fin.ext
    simp [firstAdditionArgument, valueZero]
  role_sorted := by
    intro index parameter selected
    have equal : index = secondAdditionArgument := by
      cases Decidable.em (index = secondAdditionArgument) with
      | inl equal => exact equal
      | inr different => simp [additionRole, different] at selected
    subst index
    have parameterZero : parameter = 0 := by
      apply Fin.ext
      have parameterBound := parameter.isLt
      have parameterLength : additionParameterSorts.length = 1 := rfl
      omega
    subst parameter
    simp [additionArgumentSorts, secondAdditionArgument]
  parameterArgument := fun _ => secondAdditionArgument
  role_parameter := fun parameter => by
    change additionRole secondAdditionArgument = some parameter
    have parameterZero : parameter = 0 := by
      apply Fin.ext
      have parameterBound := parameter.isLt
      have parameterLength : additionParameterSorts.length = 1 := rfl
      omega
    subst parameter
    simp [additionRole]
  role_injective := by
    intro left right parameter leftRole rightRole
    have leftSecond : left = secondAdditionArgument := by
      cases Decidable.em (left = secondAdditionArgument) with
      | inl equal => exact equal
      | inr different => simp [additionRole, different] at leftRole
    have rightSecond : right = secondAdditionArgument := by
      cases Decidable.em (right = secondAdditionArgument) with
      | inl equal => exact equal
      | inr different => simp [additionRole, different] at rightRole
    exact leftSecond.trans rightSecond.symm

abbrev additionEquationScope : List ValueSort :=
  description.grammar.fields successorConstructor ++
    additionPlan.parameterSorts

abbrev additionParameter : Term signature [ValueSort.number] ValueSort.number :=
  .var (Var.indexed [ValueSort.number] 0)

abbrev zeroEntry : Var
    (description.grammar.fields zeroConstructor ++
      additionPlan.parameterSorts) ValueSort.number :=
  Var.under (description.grammar.fields zeroConstructor)
    (Var.indexed additionParameterSorts
      (Fin.mk 0 (by simp [additionParameterSorts])))

def zeroEquation : Equation description Symbol.addition ValueSort.number
    additionPlan zeroConstructor where
  right := .var zeroEntry

abbrev successorParameterEntry :
    Var additionEquationScope ValueSort.number :=
  Var.under [ValueSort.number] (Var.indexed [ValueSort.number] 0)

abbrev successorParameter :
    Term signature additionEquationScope ValueSort.number :=
  .var successorParameterEntry

abbrev successorChildEntry :
    Var additionEquationScope ValueSort.number :=
  Var.inPrefix (V := [ValueSort.number])
    [ValueSort.number] (Fin.mk 0 Nat.zero_lt_one)

abbrev successorChild :
    Term signature additionEquationScope ValueSort.number :=
  .var successorChildEntry

theorem successorArity :
    (signature.functionArguments Symbol.successor).length = 1 := rfl

abbrev additionArguments :
    (index : Fin (signature.functionArguments .addition).length) ->
      Term signature additionEquationScope
    (signature.functionArguments Symbol.addition)[index]
  | Fin.mk 0 _ => successorChild
  | Fin.mk 1 _ => successorParameter

abbrev successorCall : Term signature additionEquationScope ValueSort.number :=
  Term.apply (signature := signature) (V := additionEquationScope)
    Symbol.addition additionArguments

def successorEquation : Equation description Symbol.addition ValueSort.number
    additionPlan successorConstructor where
  right :=
    Term.apply Symbol.successor (fun _ => successorCall)

abbrev additionDefinition : FunctionDefinition description where
  function := Symbol.addition
  recursiveSort := .number
  plan := additionPlan
  equation
    | Subtype.mk .zero _ => zeroEquation
    | Subtype.mk .successor _ => successorEquation

theorem additionDifferent (symbol : Symbol)
    (same : symbol = additionDefinition.function) :
    (symbol = Symbol.addition) := same

theorem successorDifferent :
    (Symbol.successor = additionDefinition.function) -> False := by
  intro equal
  cases equal

theorem zeroDifferent :
    (Symbol.zero = additionDefinition.function) -> False := by
  intro equal
  cases equal

abbrev additionArgumentStrict :
    forall index, additionDefinition.StrictBody (additionArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero => exact .var _
      | succ older =>
          cases older with
          | zero => exact .var _
          | succ impossible =>
              simp at bound
              omega

abbrev successorCallStrict :
    additionDefinition.StrictBody successorCall := by
  apply FunctionDefinition.StrictBody.self
  exact additionArgumentStrict
  exact {
    index := Fin.mk 0 Nat.zero_lt_one
    sameSort := rfl
    term_eq := rfl
  }

abbrev successorRightStrict :
    additionDefinition.StrictBody successorEquation.right := by
  apply FunctionDefinition.StrictBody.other successorDifferent
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero => exact successorCallStrict
      | succ older =>
          simp at bound

abbrev zeroRightStrict :
    additionDefinition.StrictBody zeroEquation.right := by
  exact FunctionDefinition.StrictBody.var
    (definition := additionDefinition)
    (constructor := zeroConstructor) zeroEntry

abbrev additionArgumentStrictFirst :
    additionDefinition.StrictBody
      (additionArguments firstAdditionArgument) :=
  FunctionDefinition.StrictBody.var
    (definition := additionDefinition) successorChildEntry

abbrev additionArgumentStrictSecond :
    additionDefinition.StrictBody
      (additionArguments secondAdditionArgument) :=
  FunctionDefinition.StrictBody.var
    (definition := additionDefinition) successorParameterEntry

theorem additionArgumentStrictFirst_eq :
    additionArgumentStrict firstAdditionArgument =
      additionArgumentStrictFirst := rfl

theorem additionArgumentStrictSecond_eq :
    additionArgumentStrict secondAdditionArgument =
      additionArgumentStrictSecond := rfl

abbrev additionArgumentOrdered :
    forall index, FunctionDefinition.HelperOrdered functionRank
      additionDefinition.function (additionArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero => exact .var _
      | succ older =>
          cases older with
          | zero => exact .var _
          | succ impossible =>
              simp at bound
              omega

abbrev successorCallOrdered :
    FunctionDefinition.HelperOrdered functionRank additionDefinition.function
      successorCall :=
  .self (sort := ValueSort.number) additionArguments additionArgumentOrdered

abbrev successorRightOrdered :
    FunctionDefinition.HelperOrdered functionRank additionDefinition.function
      successorEquation.right :=
  .other (sort := ValueSort.number) successorDifferent (by decide)
    (fun _ => successorCall)
    (fun _ => successorCallOrdered)

abbrev zeroRightOrdered :
    FunctionDefinition.HelperOrdered functionRank additionDefinition.function
      zeroEquation.right :=
  .var zeroEntry

abbrev additionStrict : additionDefinition.StrictDefinition where
  strict
    | Subtype.mk .zero _ => zeroRightStrict
    | Subtype.mk .successor _ => successorRightStrict

abbrev additionChecked : CheckedDefinition functionRank additionDefinition where
  strict := additionStrict
  ordered
    | Subtype.mk .zero _ => zeroRightOrdered
    | Subtype.mk .successor _ => successorRightOrdered

/-- Interpret selected constructors as their generated tree nodes. -/
abbrev constructorHelpers : additionDefinition.Helpers where
  interpret
    | .zero, _, _ => zero
    | .successor, _, arguments => successor (arguments 0)
    | .addition, different, _ => False.elim (different rfl)

abbrev parameterEnv (value : Code) :
    TreeEnv description.grammar additionPlan.parameterSorts :=
  TreeEnv.ofValues (grammar := description.grammar) [ValueSort.number]
    (fun index => Fin.cases value (fun impossible => nomatch impossible) index)

/-- The one static argument of addition is evaluated as the unchanged right
operand after a recursive call. -/
theorem additionNextParameters (left right : Code)
    (recursive : FunctionDefinition.RecursiveCall additionDefinition
      successorConstructor) :
    TreeEnv.ofValues (grammar := description.grammar)
        additionDefinition.plan.parameterSorts (fun index =>
          let argument := additionDefinition.plan.parameterArgument index
          let value := FunctionDefinition.evaluateStrict
            additionDefinition constructorHelpers
            (additionArgumentStrict argument) recursive
            (TreeEnv.extendPrefix
              (description.grammar.fields successorConstructor)
              (fun index => Fin.cases left
                (fun impossible => nomatch impossible) index)
              (parameterEnv right))
          cast (congrArg (Data.Tree description.grammar)
            (additionDefinition.plan.role_sorted argument index
              (additionDefinition.plan.role_parameter index))) value) =
      parameterEnv right := by
  apply TreeEnv.ofValues_congr
  intro index
  have indexZero : index = (0 : Fin additionParameterSorts.length) := by
    apply Fin.ext
    have indexBound := index.isLt
    have parameterLength :
        additionDefinition.plan.parameterSorts.length = 1 := rfl
    omega
  subst index
  dsimp only
  rw [additionArgumentStrictSecond_eq]
  change cast _ (FunctionDefinition.evaluateStrict additionDefinition
      constructorHelpers (FunctionDefinition.StrictBody.var
        (definition := additionDefinition) successorParameterEntry)
      recursive (TreeEnv.extendPrefix
        (description.grammar.fields successorConstructor)
        (fun index => Fin.cases left
          (fun impossible => nomatch impossible) index)
        (parameterEnv right))) = right
  rw [FunctionDefinition.evaluateStrict_var]
  rw [cast_eq]
  simp [successorParameterEntry, Var.under, Var.indexed,
    TreeEnv.extendPrefix, TreeEnv.extend, parameterEnv, TreeEnv.ofValues]

def addition (left right : Code) : Code :=
  additionDefinition.run additionStrict constructorHelpers
    (parameterEnv right) left

theorem addition_zero (right : Code) :
    addition zero right = right := by
  rw [addition, FunctionDefinition.run_node]
  change additionDefinition.evaluateStrict constructorHelpers
    (term := Term.var zeroEntry)
    (FunctionDefinition.StrictBody.var
      (definition := additionDefinition) zeroEntry) _ _ = right
  rw [FunctionDefinition.evaluateStrict_var]
  simp [parameterEnv, TreeEnv.ofValues, TreeEnv.extendPrefix,
    zeroEntry, Var.under, Var.indexed]

theorem addition_successor (left right : Code) :
    addition (successor left) right = successor (addition left right) := by
  rw [addition, FunctionDefinition.run_node]
  change additionDefinition.evaluateStrict constructorHelpers
    (term := Term.apply Symbol.successor (fun _ => successorCall))
    (FunctionDefinition.StrictBody.other
      (definition := additionDefinition)
      (symbol := Symbol.successor)
      successorDifferent (fun _ => successorCall)
      (fun _ => successorCallStrict)) _ _ =
    successor (addition left right)
  rw [FunctionDefinition.evaluateStrict_other]
  simp only [constructorHelpers]
  rw [FunctionDefinition.evaluateStrict_self]
  let recursive : FunctionDefinition.RecursiveCall additionDefinition
      successorConstructor :=
    fun newParameters index childSort =>
      additionDefinition.runWith additionStrict constructorHelpers
        left childSort newParameters
  have next := additionNextParameters left right recursive
  have runAgree := congrArg
    (fun nextParameters =>
      additionDefinition.runWith additionStrict constructorHelpers
        left rfl nextParameters)
    next
  apply congrArg successor
  rw [addition]
  exact runAgree

theorem addition_two_one : addition two one = three := rfl

theorem addition_total (left right : Code) :
    exists result : Code, addition left right = result :=
  additionDefinition.run_total additionStrict constructorHelpers
    (parameterEnv right) left

end Logic.Reasoning.RecursionExamples
