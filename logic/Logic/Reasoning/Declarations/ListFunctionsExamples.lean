import Logic.Reasoning.Declarations.DataEquality
import Logic.Reasoning.Declarations.ListRecursionExamples

/-! Checked list length and maximum examples. Length demonstrates a direct
recursive call and the successor constructor. Maximum calls the nonrecursive
maxCombine helper, whose number order is defined below. -/

namespace Logic.Reasoning.ListRecursionExamples

open Logic.Reasoning
open AppendReasoning

/-- The numeric value represented by a generated unary natural number. -/
def numberValue : Code ValueSort.number -> Nat :=
  Data.Tree.fold description.grammar (fun _ => Nat)
    (fun constructor children =>
      match constructor with
      | Subtype.mk .natZero _ => 0
      | Subtype.mk .natSucc _ => children 0 + 1
      | _ => 0)

@[simp] theorem numberValue_zero : numberValue zero = 0 := rfl

@[simp] theorem numberValue_successor (value : Code ValueSort.number) :
    numberValue (successor value) = numberValue value + 1 := rfl

/-- Executable strict order on generated unary natural numbers. This is a
metalanguage helper, not a decision procedure for R propositions. -/
def numberLess (left right : Code ValueSort.number) : Bool :=
  decide (numberValue left < numberValue right)

theorem numberLess_iff (left right : Code ValueSort.number) :
    numberLess left right = true <-> numberValue left < numberValue right := by
  simp [numberLess]

theorem numberLess_zero_zero : numberLess zero zero = false := rfl

theorem numberLess_zero_one :
    numberLess zero (successor zero) = true := rfl

theorem numberLess_one_zero :
    numberLess (successor zero) zero = false := rfl

/-- Maximum of two generated natural numbers. Equal values retain the left
argument. This is the nonrecursive helper used by maximum. -/
def maxCode (left right : Code ValueSort.number) : Code ValueSort.number :=
  if numberLess left right then right else left

theorem maxCode_idempotent (value : Code ValueSort.number) :
    maxCode value value = value := by
  unfold maxCode
  simp [numberLess]

theorem maxCode_zero_one :
    maxCode zero (successor zero) = successor zero := rfl

theorem maxCode_one_zero :
    maxCode (successor zero) zero = successor zero := rfl

def oneNumber : Code ValueSort.number := successor zero

def twoNumber : Code ValueSort.number := successor oneNumber

/-! ### Checked list length -/

abbrev lengthFields : List Kind :=
  description.grammar.fields consConstructor ++ lengthPlan.parameterSorts

abbrev lengthConsHeadEntry : Var lengthFields ValueSort.number :=
  Var.inPrefix (V := []) lengthFields
    (Fin.mk 0 (by decide) : Fin lengthFields.length)

abbrev lengthConsTailEntry : Var lengthFields ValueSort.list :=
  Var.inPrefix (V := []) lengthFields
    (Fin.mk 1 (by decide) : Fin lengthFields.length)

abbrev lengthConsHead : Term signature lengthFields ValueSort.number :=
  .var lengthConsHeadEntry

abbrev lengthConsTail : Term signature lengthFields ValueSort.list :=
  .var lengthConsTailEntry

def lengthNilEquation : Equation description Symbol.length ValueSort.list
    lengthPlan nilConstructor where
  right := Term.apply (signature := signature)
    (V := description.grammar.fields nilConstructor ++
      lengthPlan.parameterSorts)
    Symbol.natZero (fun index => nomatch index)

abbrev lengthConsArguments :
    (index : Fin (signature.functionArguments Symbol.length).length) ->
      Term signature lengthFields
        (signature.functionArguments Symbol.length)[index] :=
  fun index => Fin.cases lengthConsTail
    (fun impossible => nomatch impossible) index

abbrev lengthConsCall : Term signature lengthFields ValueSort.number :=
  Term.apply (signature := signature) (V := lengthFields)
    Symbol.length lengthConsArguments

def lengthConsEquation : Equation description Symbol.length ValueSort.list
    lengthPlan consConstructor where
  right := successorTerm lengthConsCall

abbrev lengthDefinition : FunctionDefinition description where
  function := Symbol.length
  recursiveSort := ValueSort.list
  plan := lengthPlan
  equation
    | Subtype.mk .listNil _ => lengthNilEquation
    | Subtype.mk .listCons _ => lengthConsEquation

theorem natZeroDifferentLength :
    (Symbol.natZero = lengthDefinition.function) -> False := by
  intro equal
  cases equal

theorem natSuccDifferentLength :
    (Symbol.natSucc = lengthDefinition.function) -> False := by
  intro equal
  cases equal

theorem listConsDifferentLength :
    (Symbol.listCons = lengthDefinition.function) -> False := by
  intro equal
  cases equal

abbrev lengthArgumentStrict :
    forall index, lengthDefinition.StrictBody
      (constructor := consConstructor) (lengthConsArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero =>
          exact FunctionDefinition.StrictBody.var
            (definition := lengthDefinition)
            (constructor := consConstructor) lengthConsTailEntry
      | succ older =>
          have lengthOne :
              (signature.functionArguments Symbol.length).length = 1 := rfl
          omega

abbrev lengthConsCallStrict :
    lengthDefinition.StrictBody (constructor := consConstructor)
      lengthConsCall := by
  apply FunctionDefinition.StrictBody.self
  exact lengthArgumentStrict
  exact {
    index := Fin.mk 1 (by decide)
    sameSort := rfl
    term_eq := rfl
  }

abbrev lengthSuccessorArguments :
    (index : Fin (signature.functionArguments Symbol.natSucc).length) ->
      Term signature lengthFields
        (signature.functionArguments Symbol.natSucc)[index] :=
  fun index => Fin.cases lengthConsCall
    (fun impossible => nomatch impossible) index

abbrev lengthSuccessorArgumentStrict :
    forall index, lengthDefinition.StrictBody
      (constructor := consConstructor)
      (lengthSuccessorArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero => exact lengthConsCallStrict
      | succ older =>
          have successorOne :
              (signature.functionArguments Symbol.natSucc).length = 1 := rfl
          omega

abbrev lengthConsRightStrict :
    lengthDefinition.StrictBody (constructor := consConstructor)
      lengthConsEquation.right := by
  unfold lengthConsEquation
  unfold successorTerm
  change lengthDefinition.StrictBody
    (constructor := consConstructor)
    (Term.apply (signature := signature) (V := lengthFields)
      Symbol.natSucc lengthSuccessorArguments)
  apply FunctionDefinition.StrictBody.other natSuccDifferentLength
  exact lengthSuccessorArgumentStrict

abbrev lengthNilRightStrict :
    lengthDefinition.StrictBody (constructor := nilConstructor)
      lengthNilEquation.right := by
  change lengthDefinition.StrictBody
    (constructor := nilConstructor)
    (Term.apply (signature := signature)
      (V := description.grammar.fields nilConstructor ++
        lengthPlan.parameterSorts) Symbol.natZero
      (fun index : Fin (signature.functionArguments Symbol.natZero).length =>
        nomatch index))
  exact FunctionDefinition.StrictBody.other
    (definition := lengthDefinition)
    (constructor := nilConstructor)
    (symbol := Symbol.natZero) natZeroDifferentLength
    (fun index => nomatch index) (fun index => nomatch index)

abbrev lengthStrict : lengthDefinition.StrictDefinition where
  strict
    | Subtype.mk .listNil _ => lengthNilRightStrict
    | Subtype.mk .listCons _ => lengthConsRightStrict

abbrev lengthArgumentOrdered :
    forall index, FunctionDefinition.HelperOrdered functionRank
      lengthDefinition.function (lengthConsArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero => exact .var lengthConsTailEntry
      | succ older =>
          have lengthOne :
              (signature.functionArguments Symbol.length).length = 1 := rfl
          omega

abbrev lengthConsCallOrdered :
    FunctionDefinition.HelperOrdered functionRank lengthDefinition.function
      lengthConsCall :=
  .self (sort := ValueSort.number) lengthConsArguments
    lengthArgumentOrdered

abbrev lengthSuccessorArgumentOrdered :
    forall index, FunctionDefinition.HelperOrdered functionRank
      lengthDefinition.function (lengthSuccessorArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero => exact lengthConsCallOrdered
      | succ older =>
          have successorOne :
              (signature.functionArguments Symbol.natSucc).length = 1 := rfl
          omega

abbrev lengthConsRightOrdered :
    FunctionDefinition.HelperOrdered functionRank lengthDefinition.function
      lengthConsEquation.right := by
  unfold lengthConsEquation
  unfold successorTerm
  exact .other (sort := ValueSort.number) natSuccDifferentLength (by decide)
    lengthSuccessorArguments lengthSuccessorArgumentOrdered

abbrev lengthNilRightOrdered :
    FunctionDefinition.HelperOrdered functionRank lengthDefinition.function
      lengthNilEquation.right :=
  .other (sort := ValueSort.number) natZeroDifferentLength (by decide)
    (fun index : Fin (signature.functionArguments Symbol.natZero).length =>
      nomatch index)
    (fun index : Fin (signature.functionArguments Symbol.natZero).length =>
      nomatch index)

abbrev lengthChecked : CheckedDefinition functionRank lengthDefinition where
  strict := lengthStrict
  ordered
    | Subtype.mk .listNil _ => lengthNilRightOrdered
    | Subtype.mk .listCons _ => lengthConsRightOrdered

abbrev lengthHelpers : lengthDefinition.Helpers where
  interpret
    | .natZero, _, _ => zero
    | .natSucc, _, arguments => successor (arguments 0)
    | .listNil, _, _ => nil
    | .listCons, _, arguments => cons (arguments 0) (arguments 1)
    | .length, different, _ => False.elim (different rfl)
    | .append, _, _ => nil
    | .maxCombine, _, _ => zero
    | .maximum, _, _ => zero

abbrev lengthParameters : TreeEnv description.grammar lengthPlan.parameterSorts := by
  exact TreeEnv.ofValues (grammar := description.grammar) [] (fun index => nomatch index)

def lengthCode (value : Code ValueSort.list) : Code ValueSort.number :=
  lengthDefinition.run lengthStrict lengthHelpers lengthParameters value

theorem length_nil : lengthCode nil = zero := by
  rw [lengthCode, FunctionDefinition.run_node]
  change lengthDefinition.evaluateStrict lengthHelpers
    (term := Term.apply (signature := signature)
      (V := description.grammar.fields nilConstructor ++
        lengthPlan.parameterSorts) Symbol.natZero
      (fun index => nomatch index))
    (FunctionDefinition.StrictBody.other
      (definition := lengthDefinition) (constructor := nilConstructor)
      (symbol := Symbol.natZero) natZeroDifferentLength
      (fun index => nomatch index) (fun index => nomatch index)) _ _ = zero
  rw [FunctionDefinition.evaluateStrict_other]

theorem length_cons (head : Code ValueSort.number)
    (tail : Code ValueSort.list) :
    lengthCode (cons head tail) = successor (lengthCode tail) := by
  rw [lengthCode, FunctionDefinition.run_node]
  change lengthDefinition.evaluateStrict lengthHelpers
    (term := Term.apply (signature := signature) (V := lengthFields)
      Symbol.natSucc lengthSuccessorArguments)
    (FunctionDefinition.StrictBody.other
      (definition := lengthDefinition) (constructor := consConstructor)
      (symbol := Symbol.natSucc) natSuccDifferentLength
      lengthSuccessorArguments lengthSuccessorArgumentStrict) _ _ =
    successor (lengthCode tail)
  rw [FunctionDefinition.evaluateStrict_other]
  simp only [lengthHelpers]
  congr 1

/-! ### Checked list maximum with a nonrecursive combining helper -/

abbrev maximumFields : List Kind :=
  description.grammar.fields consConstructor ++ maximumPlan.parameterSorts

abbrev maximumConsHeadEntry : Var maximumFields ValueSort.number :=
  Var.inPrefix (V := []) (description.grammar.fields consConstructor)
    (Fin.mk 0 (by decide) :
      Fin (description.grammar.fields consConstructor).length)

abbrev maximumConsTailEntry : Var maximumFields ValueSort.list :=
  Var.inPrefix (V := []) (description.grammar.fields consConstructor)
    (Fin.mk 1 (by decide) :
      Fin (description.grammar.fields consConstructor).length)

abbrev maximumConsHead : Term signature maximumFields ValueSort.number :=
  .var maximumConsHeadEntry

abbrev maximumConsTail : Term signature maximumFields ValueSort.list :=
  .var maximumConsTailEntry

def maximumNilEquation : Equation description Symbol.maximum ValueSort.list
    maximumPlan nilConstructor where
  right := Term.apply (signature := signature)
    (V := description.grammar.fields nilConstructor ++
      maximumPlan.parameterSorts)
    Symbol.natZero (fun index => nomatch index)

abbrev maximumConsArguments :
    (index : Fin (signature.functionArguments Symbol.maximum).length) ->
      Term signature maximumFields
        (signature.functionArguments Symbol.maximum)[index] :=
  fun index => Fin.cases maximumConsTail
    (fun impossible => nomatch impossible) index

abbrev maximumConsCall : Term signature maximumFields ValueSort.number :=
  Term.apply (signature := signature) (V := maximumFields)
    Symbol.maximum maximumConsArguments

abbrev maximumCombineArguments :
    (index : Fin (signature.functionArguments Symbol.maxCombine).length) ->
      Term signature maximumFields
        (signature.functionArguments Symbol.maxCombine)[index] :=
  fun index => Fin.cases maximumConsHead
    (fun older => Fin.cases maximumConsCall
      (fun impossible => nomatch impossible) older) index

abbrev maximumConsCallCombined :
    Term signature maximumFields ValueSort.number :=
  Term.apply (signature := signature) (V := maximumFields)
    Symbol.maxCombine maximumCombineArguments

def maximumConsEquation : Equation description Symbol.maximum ValueSort.list
    maximumPlan consConstructor where
  right := maximumConsCallCombined

abbrev maximumDefinition : FunctionDefinition description where
  function := Symbol.maximum
  recursiveSort := ValueSort.list
  plan := maximumPlan
  equation
    | Subtype.mk .listNil _ => maximumNilEquation
    | Subtype.mk .listCons _ => maximumConsEquation

theorem natZeroDifferentMaximum :
    (Symbol.natZero = maximumDefinition.function) -> False := by
  intro equal
  cases equal

theorem maxCombineDifferentMaximum :
    (Symbol.maxCombine = maximumDefinition.function) -> False := by
  intro equal
  cases equal

abbrev maximumArgumentStrict :
    forall index, maximumDefinition.StrictBody
      (constructor := consConstructor) (maximumConsArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero =>
          exact FunctionDefinition.StrictBody.var
            (definition := maximumDefinition)
            (constructor := consConstructor) maximumConsTailEntry
      | succ older =>
          have maximumOne :
              (signature.functionArguments Symbol.maximum).length = 1 := rfl
          omega

abbrev maximumConsCallStrict :
    maximumDefinition.StrictBody (constructor := consConstructor)
      maximumConsCall := by
  apply FunctionDefinition.StrictBody.self
  exact maximumArgumentStrict
  exact {
    index := Fin.mk 1 (by decide)
    sameSort := rfl
    term_eq := rfl
  }

abbrev maximumCombineArgumentStrict :
    forall index, maximumDefinition.StrictBody
      (constructor := consConstructor)
      (maximumCombineArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero =>
          exact FunctionDefinition.StrictBody.var
            (definition := maximumDefinition)
            (constructor := consConstructor) maximumConsHeadEntry
      | succ older =>
          cases older with
          | zero => exact maximumConsCallStrict
          | succ impossible =>
              have maximumCombineTwo :
                  (signature.functionArguments Symbol.maxCombine).length = 2 := rfl
              omega

abbrev maximumConsRightStrict :
    maximumDefinition.StrictBody (constructor := consConstructor)
      maximumConsEquation.right := by
  change maximumDefinition.StrictBody
    (constructor := consConstructor)
    (Term.apply (signature := signature) (V := maximumFields)
      Symbol.maxCombine maximumCombineArguments)
  apply FunctionDefinition.StrictBody.other maxCombineDifferentMaximum
  exact maximumCombineArgumentStrict

abbrev maximumNilRightStrict :
    maximumDefinition.StrictBody (constructor := nilConstructor)
      maximumNilEquation.right := by
  change maximumDefinition.StrictBody (constructor := nilConstructor)
    (Term.apply (signature := signature)
      (V := description.grammar.fields nilConstructor ++
        maximumPlan.parameterSorts) Symbol.natZero
      (fun index : Fin (signature.functionArguments Symbol.natZero).length =>
        nomatch index))
  exact FunctionDefinition.StrictBody.other
    (definition := maximumDefinition) (constructor := nilConstructor)
    (symbol := Symbol.natZero) natZeroDifferentMaximum
    (fun index => nomatch index) (fun index => nomatch index)

abbrev maximumStrict : maximumDefinition.StrictDefinition where
  strict
    | Subtype.mk .listNil _ => maximumNilRightStrict
    | Subtype.mk .listCons _ => maximumConsRightStrict

abbrev maximumArgumentOrdered :
    forall index, FunctionDefinition.HelperOrdered functionRank
      maximumDefinition.function (maximumConsArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero => exact .var maximumConsTailEntry
      | succ older =>
          have maximumOne :
              (signature.functionArguments Symbol.maximum).length = 1 := rfl
          omega

abbrev maximumConsCallOrdered :
    FunctionDefinition.HelperOrdered functionRank maximumDefinition.function
      maximumConsCall :=
  .self (sort := ValueSort.number) maximumConsArguments
    maximumArgumentOrdered

abbrev maximumCombineArgumentOrdered :
    forall index, FunctionDefinition.HelperOrdered functionRank
      maximumDefinition.function (maximumCombineArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero => exact .var maximumConsHeadEntry
      | succ older =>
          cases older with
          | zero => exact maximumConsCallOrdered
          | succ impossible =>
              have maximumCombineTwo :
                  (signature.functionArguments Symbol.maxCombine).length = 2 := rfl
              omega

abbrev maximumConsRightOrdered :
    FunctionDefinition.HelperOrdered functionRank maximumDefinition.function
      maximumConsEquation.right := by
  change FunctionDefinition.HelperOrdered functionRank maximumDefinition.function
    (Term.apply (signature := signature) (V := maximumFields)
      Symbol.maxCombine maximumCombineArguments)
  exact .other (sort := ValueSort.number) maxCombineDifferentMaximum
    (by decide) maximumCombineArguments maximumCombineArgumentOrdered

abbrev maximumNilRightOrdered :
    FunctionDefinition.HelperOrdered functionRank maximumDefinition.function
      maximumNilEquation.right :=
  .other (sort := ValueSort.number) natZeroDifferentMaximum (by decide)
    (fun index : Fin (signature.functionArguments Symbol.natZero).length =>
      nomatch index)
    (fun index : Fin (signature.functionArguments Symbol.natZero).length =>
      nomatch index)

abbrev maximumChecked : CheckedDefinition functionRank maximumDefinition where
  strict := maximumStrict
  ordered
    | Subtype.mk .listNil _ => maximumNilRightOrdered
    | Subtype.mk .listCons _ => maximumConsRightOrdered

abbrev maximumHelpers : maximumDefinition.Helpers where
  interpret
    | .natZero, _, _ => zero
    | .natSucc, _, arguments => successor (arguments 0)
    | .listNil, _, _ => nil
    | .listCons, _, arguments => cons (arguments 0) (arguments 1)
    | .length, _, _ => zero
    | .append, _, _ => nil
    | .maxCombine, _, arguments => maxCode (arguments 0) (arguments 1)
    | .maximum, different, _ => False.elim (different rfl)

abbrev maximumParameters :
    TreeEnv description.grammar maximumPlan.parameterSorts :=
  TreeEnv.ofValues (grammar := description.grammar) [] (fun index => nomatch index)

def maximumCode (value : Code ValueSort.list) : Code ValueSort.number :=
  maximumDefinition.run maximumStrict maximumHelpers maximumParameters value

theorem maximum_nil : maximumCode nil = zero := by
  rw [maximumCode, FunctionDefinition.run_node]
  change maximumDefinition.evaluateStrict maximumHelpers
    (term := Term.apply (signature := signature)
      (V := description.grammar.fields nilConstructor ++
        maximumPlan.parameterSorts) Symbol.natZero
      (fun index => nomatch index))
    (FunctionDefinition.StrictBody.other
      (definition := maximumDefinition) (constructor := nilConstructor)
      (symbol := Symbol.natZero) natZeroDifferentMaximum
      (fun index => nomatch index) (fun index => nomatch index)) _ _ = zero
  rw [FunctionDefinition.evaluateStrict_other]

theorem maximum_cons (head : Code ValueSort.number)
    (tail : Code ValueSort.list) :
    maximumCode (cons head tail) =
      maxCode head (maximumCode tail) := by
  rw [maximumCode, FunctionDefinition.run_node]
  change maximumDefinition.evaluateStrict maximumHelpers
    (term := Term.apply (signature := signature) (V := maximumFields)
      Symbol.maxCombine maximumCombineArguments)
    (FunctionDefinition.StrictBody.other
      (definition := maximumDefinition) (constructor := consConstructor)
      (symbol := Symbol.maxCombine) maxCombineDifferentMaximum
      maximumCombineArguments maximumCombineArgumentStrict) _ _ =
    maxCode head (maximumCode tail)
  rw [FunctionDefinition.evaluateStrict_other]
  simp only [maximumHelpers]
  congr 2

/-! ### Concrete equality and recursive-function tests -/

/-- Executable equality succeeds on the same list constructor and fields. -/
theorem equal_nil_positive :
    Data.Tree.equal description.grammar nil nil = true :=
  Data.Tree.equal_complete (grammar := description.grammar) rfl

/-- Executable equality rejects two list codes with different constructor
identifiers. -/
theorem equal_nil_cons_negative (head : Code ValueSort.number)
    (tail : Code ValueSort.list) :
    Data.Tree.equal description.grammar nil (cons head tail) = false := by
  apply Data.Tree.equal_false_of_ne
  intro equal
  have tags := congrArg (Data.Tree.tag description.grammar) equal
  simp [nil, cons, Data.Tree.tag_node, description, functionId] at tags

/-- Executable equality succeeds on generated natural numbers. -/
theorem equal_number_positive :
    Data.Tree.equal description.grammar oneNumber oneNumber = true :=
  Data.Tree.equal_complete (grammar := description.grammar) rfl

/-- Executable equality rejects zero and its successor. -/
theorem equal_zero_successor_negative :
    Data.Tree.equal description.grammar zero (successor zero) = false := by
  apply Data.Tree.equal_false_of_ne
  intro equal
  have tags := congrArg (Data.Tree.tag description.grammar) equal
  simp [zero, successor, Data.Tree.tag_node, description, functionId] at tags

theorem length_two :
    lengthCode (cons twoNumber (cons oneNumber nil)) = twoNumber := by
  rw [length_cons, length_cons, length_nil]
  rfl

theorem maximum_two :
    maximumCode (cons twoNumber (cons oneNumber nil)) = twoNumber := by
  rw [maximum_cons, maximum_cons, maximum_nil]
  unfold oneNumber twoNumber maxCode numberLess
  rfl

end Logic.Reasoning.ListRecursionExamples
