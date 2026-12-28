import Logic.Reasoning.Declarations.RecursionDerivation

/-! Generated natural numbers and lists in separate finite-tree carriers,
with checked list append, length, and maximum skeletons. -/

namespace Logic.Reasoning.ListRecursionExamples

open Logic.Reasoning

inductive ValueSort where
  | number
  | list
  deriving DecidableEq

abbrev Kind := ValueSort

inductive Symbol where
  | natZero
  | natSucc
  | listNil
  | listCons
  | length
  | append
  | maxCombine
  | maximum
  deriving DecidableEq

def functionId : Symbol -> Nat
  | .natZero => 0
  | .natSucc => 1
  | .listNil => 2
  | .listCons => 3
  | .length => 4
  | .append => 5
  | .maxCombine => 6
  | .maximum => 7

theorem functionId_injective : forall {left right : Symbol},
    functionId left = functionId right -> left = right := by
  intro left right equal
  cases left <;> cases right <;> simp [functionId] at equal
  all_goals rfl

def functionRank : Symbol -> Nat
  | .natZero => 0
  | .natSucc => 0
  | .listNil => 0
  | .listCons => 0
  | .length => 1
  | .append => 1
  | .maxCombine => 0
  | .maximum => 1

abbrev signature : Signature Kind where
  Function := Symbol
  Relation := Empty
  functionId := functionId
  relationId := fun relation => nomatch relation
  functionArguments
    | .natZero => []
    | .natSucc => [.number]
    | .listNil => []
    | .listCons => [.number, .list]
    | .length => [.list]
    | .append => [.list, .list]
    | .maxCombine => [.number, .number]
    | .maximum => [.list]
  functionResult
    | .natZero => .number
    | .natSucc => .number
    | .listNil => .list
    | .listCons => .list
    | .length => .number
    | .append => .list
    | .maxCombine => .number
    | .maximum => .number
  relationArguments := fun relation => nomatch relation
  functionId_injective := functionId_injective
  relationId_injective := by
    intro relation left right
    cases relation

inductive Constructor where
  | natZero
  | natSucc
  | listNil
  | listCons
  deriving DecidableEq

abbrev constructorFunction : Constructor -> Symbol
  | .natZero => .natZero
  | .natSucc => .natSucc
  | .listNil => .listNil
  | .listCons => .listCons

theorem constructorFunction_injective : forall {left right : Constructor},
    constructorFunction left = constructorFunction right -> left = right := by
  intro left right equal
  cases left <;> cases right <;> simp [constructorFunction] at equal
  all_goals rfl

abbrev description : DataDescription Kind signature where
  Constructor := Constructor
  function := constructorFunction
  function_injective := constructorFunction_injective

abbrev Code := Data.Tree description.grammar

abbrev zeroConstructor : description.ConstructorAt ValueSort.number :=
  { val := .natZero, property := rfl }

abbrev successorConstructor : description.ConstructorAt ValueSort.number :=
  { val := .natSucc, property := rfl }

abbrev nilConstructor : description.ConstructorAt ValueSort.list :=
  { val := .listNil, property := rfl }

abbrev consConstructor : description.ConstructorAt ValueSort.list :=
  { val := .listCons, property := rfl }

abbrev zero : Code ValueSort.number :=
  Data.Tree.node zeroConstructor (fun index => nomatch index)

abbrev successor (previous : Code ValueSort.number) : Code ValueSort.number :=
  Data.Tree.node successorConstructor
    (fun index => Fin.cases previous
      (fun remaining => nomatch remaining) index)

abbrev nil : Code ValueSort.list :=
  Data.Tree.node nilConstructor (fun index => nomatch index)

abbrev cons (head : Code ValueSort.number)
    (tail : Code ValueSort.list) : Code ValueSort.list :=
  Data.Tree.node consConstructor (fun index =>
    match index with
    | Fin.mk 0 _ => head
    | Fin.mk 1 _ => tail)

def lengthPlan : @ArgumentPlan Kind signature Symbol.length ValueSort.list where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by simp)
  recursive_sort := rfl
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have bound := index.isLt
    have lengthEq : (signature.functionArguments Symbol.length).length = 1 := rfl
    omega
  role_sorted := by
    intro index parameter selected
    exact Fin.elim0 parameter
  parameterArgument := fun parameter => Fin.elim0 parameter
  role_parameter := fun parameter => Fin.elim0 parameter
  role_injective := by
    intro left right parameter leftRole rightRole
    exact Fin.elim0 parameter

def maximumPlan : @ArgumentPlan Kind signature Symbol.maximum ValueSort.list where
  parameterSorts := []
  recursiveArgument := Fin.mk 0 (by simp)
  recursive_sort := rfl
  role := fun _ => none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have bound := index.isLt
    have lengthEq : (signature.functionArguments Symbol.maximum).length = 1 := rfl
    omega
  role_sorted := by
    intro index parameter selected
    exact Fin.elim0 parameter
  parameterArgument := fun parameter => Fin.elim0 parameter
  role_parameter := fun parameter => Fin.elim0 parameter
  role_injective := by
    intro left right parameter leftRole rightRole
    exact Fin.elim0 parameter

abbrev appendPlan : @ArgumentPlan Kind signature Symbol.append ValueSort.list where
  parameterSorts := [ValueSort.list]
  recursiveArgument := Fin.mk 0 (by simp)
  recursive_sort := rfl
  role := fun index => if index.val = 1 then some 0 else none
  role_recursive := rfl
  role_other_none := by
    intro index selected
    apply Fin.ext
    have bound := index.isLt
    have lengthEq : (signature.functionArguments Symbol.append).length = 2 := rfl
    by_cases one : index.val = 1
    case pos => simp [one] at selected
    case neg =>
      change index.val = 0
      omega
  role_sorted := by
    intro index parameter selected
    have parameterZero : parameter = (0 : Fin [ValueSort.list].length) := by
      apply Fin.ext
      have bound := parameter.isLt
      have lengthEq : [ValueSort.list].length = 1 := rfl
      omega
    subst parameter
    have one : index.val = 1 := by
      apply Classical.byContradiction
      intro different
      simp [different] at selected
    simp [signature, one]
  parameterArgument := fun _ => Fin.mk 1 (by simp)
  role_parameter := by
    intro parameter
    have parameterZero : parameter = (0 : Fin [ValueSort.list].length) := by
      apply Fin.ext
      have bound := parameter.isLt
      have lengthEq : [ValueSort.list].length = 1 := rfl
      omega
    subst parameter
    simp
  role_injective := by
    intro left right parameter leftRole rightRole
    have parameterZero : parameter = (0 : Fin [ValueSort.list].length) := by
      apply Fin.ext
      have bound := parameter.isLt
      have lengthEq : [ValueSort.list].length = 1 := rfl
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

abbrev appendNilScope : List Kind :=
  description.grammar.fields nilConstructor ++ appendPlan.parameterSorts

abbrev appendNilParameter : Var appendNilScope ValueSort.list :=
  Var.under (description.grammar.fields nilConstructor)
    (Var.indexed appendPlan.parameterSorts 0)

def appendNilEquation :
    Equation description Symbol.append ValueSort.list appendPlan nilConstructor where
  right := Term.var appendNilParameter

abbrev consScope : List Kind :=
  description.grammar.fields consConstructor ++ appendPlan.parameterSorts

abbrev consHeadEntry : Var consScope ValueSort.number :=
  Var.inPrefix (V := appendPlan.parameterSorts)
    (description.grammar.fields consConstructor) 0

abbrev consTailEntry : Var consScope ValueSort.list :=
  Var.inPrefix (V := appendPlan.parameterSorts)
    (description.grammar.fields consConstructor) 1

abbrev consParameterEntry : Var consScope ValueSort.list :=
  Var.under (description.grammar.fields consConstructor)
    (Var.indexed appendPlan.parameterSorts 0)

abbrev consHead : Term signature consScope ValueSort.number :=
  .var consHeadEntry

abbrev consTail : Term signature consScope ValueSort.list :=
  .var consTailEntry

abbrev consParameter : Term signature consScope ValueSort.list :=
  .var consParameterEntry

abbrev consAppendArguments :
    (index : Fin (signature.functionArguments Symbol.append).length) ->
      Term signature consScope
        (signature.functionArguments Symbol.append)[index]
  | Fin.mk 0 _ => consTail
  | Fin.mk 1 _ => consParameter

abbrev consRecursiveCall : Term signature consScope ValueSort.list :=
  Term.apply (signature := signature) (V := consScope)
    Symbol.append consAppendArguments

abbrev consArguments :
    (index : Fin (signature.functionArguments Symbol.listCons).length) ->
      Term signature consScope
        (signature.functionArguments Symbol.listCons)[index]
  | Fin.mk 0 _ => consHead
  | Fin.mk 1 _ => consRecursiveCall

def appendConsEquation :
    Equation description Symbol.append ValueSort.list appendPlan consConstructor where
  right := Term.apply (signature := signature) (V := consScope)
    Symbol.listCons consArguments

abbrev appendDefinition : FunctionDefinition description where
  function := Symbol.append
  recursiveSort := ValueSort.list
  plan := appendPlan
  equation
    | Subtype.mk .listNil _ => appendNilEquation
    | Subtype.mk .listCons _ => appendConsEquation

theorem listConsDifferentAppend :
    (Symbol.listCons = appendDefinition.function) -> False := by
  intro equal
  cases equal

abbrev firstConsArgument :
    Fin (signature.functionArguments Symbol.listCons).length :=
  Fin.mk 0 (by decide)

abbrev secondConsArgument :
    Fin (signature.functionArguments Symbol.listCons).length :=
  Fin.mk 1 (by decide)

abbrev firstAppendArgument :
    Fin (signature.functionArguments Symbol.append).length :=
  Fin.mk 0 (by decide)

abbrev secondAppendArgument :
    Fin (signature.functionArguments Symbol.append).length :=
  Fin.mk 1 (by decide)

abbrev appendNilRightStrict :
    appendDefinition.StrictBody (constructor := nilConstructor)
      appendNilEquation.right :=
  FunctionDefinition.StrictBody.var
    (definition := appendDefinition)
    (constructor := nilConstructor) appendNilParameter

abbrev consAppendArgumentStrict :
    forall index, appendDefinition.StrictBody
      (constructor := consConstructor)
      (consAppendArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero =>
          exact FunctionDefinition.StrictBody.var
            (definition := appendDefinition)
            (constructor := consConstructor) consTailEntry
      | succ older =>
          cases older with
          | zero =>
              exact FunctionDefinition.StrictBody.var
                (definition := appendDefinition)
                (constructor := consConstructor) consParameterEntry
          | succ impossible =>
              simp at bound
              omega

abbrev consTailArgumentStrict :
    appendDefinition.StrictBody (constructor := consConstructor)
      (consAppendArguments firstAppendArgument) :=
  FunctionDefinition.StrictBody.var
    (definition := appendDefinition)
    (constructor := consConstructor) consTailEntry

abbrev consParameterArgumentStrict :
    appendDefinition.StrictBody (constructor := consConstructor)
      (consAppendArguments secondAppendArgument) :=
  FunctionDefinition.StrictBody.var
    (definition := appendDefinition)
    (constructor := consConstructor) consParameterEntry

theorem consAppendArgumentStrict_tail_eq :
    consAppendArgumentStrict firstAppendArgument =
      consTailArgumentStrict := rfl

theorem consAppendArgumentStrict_parameter_eq :
    consAppendArgumentStrict secondAppendArgument =
      consParameterArgumentStrict := rfl

abbrev consRecursiveCallStrict :
    appendDefinition.StrictBody (constructor := consConstructor)
      consRecursiveCall := by
  apply FunctionDefinition.StrictBody.self
  exact consAppendArgumentStrict
  exact {
    index := Fin.mk 1 (by decide)
    sameSort := rfl
    term_eq := rfl
  }

abbrev consOuterArgumentStrict :
    forall index, appendDefinition.StrictBody
      (constructor := consConstructor) (consArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero =>
          exact FunctionDefinition.StrictBody.var
            (definition := appendDefinition)
            (constructor := consConstructor)
            consHeadEntry
      | succ older =>
          cases older with
          | zero => exact consRecursiveCallStrict
          | succ impossible =>
              simp at bound
              omega

abbrev consHeadArgumentStrict :
    appendDefinition.StrictBody (constructor := consConstructor)
      (consArguments firstConsArgument) :=
  FunctionDefinition.StrictBody.var
    (definition := appendDefinition)
    (constructor := consConstructor) consHeadEntry

abbrev consRecursiveArgumentStrict :
    appendDefinition.StrictBody (constructor := consConstructor)
      (consArguments secondConsArgument) :=
  consRecursiveCallStrict

theorem consOuterArgumentStrict_head_eq :
    consOuterArgumentStrict firstConsArgument =
      consHeadArgumentStrict := rfl

theorem consOuterArgumentStrict_recursive_eq :
    consOuterArgumentStrict secondConsArgument =
      consRecursiveArgumentStrict := rfl

abbrev appendConsRightStrict :
    appendDefinition.StrictBody (constructor := consConstructor)
      appendConsEquation.right := by
  apply FunctionDefinition.StrictBody.other listConsDifferentAppend
  exact consOuterArgumentStrict

abbrev consAppendArgumentOrdered :
    forall index, FunctionDefinition.HelperOrdered functionRank
      appendDefinition.function (consAppendArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero => exact .var consTailEntry
      | succ older =>
          cases older with
          | zero => exact .var consParameterEntry
          | succ impossible =>
              simp at bound
              omega

abbrev consRecursiveCallOrdered :
    FunctionDefinition.HelperOrdered functionRank appendDefinition.function
      consRecursiveCall :=
  .self (sort := ValueSort.list) consAppendArguments
    consAppendArgumentOrdered

abbrev consArgumentOrdered :
    forall index, FunctionDefinition.HelperOrdered functionRank
      appendDefinition.function (consArguments index) := by
  intro index
  cases index with
  | mk value bound =>
      cases value with
      | zero => exact .var consHeadEntry
      | succ older =>
          cases older with
          | zero => exact consRecursiveCallOrdered
          | succ impossible =>
              simp at bound
              omega

abbrev appendNilRightOrdered :
    FunctionDefinition.HelperOrdered functionRank appendDefinition.function
      appendNilEquation.right :=
  .var appendNilParameter

abbrev appendConsRightOrdered :
    FunctionDefinition.HelperOrdered functionRank appendDefinition.function
      appendConsEquation.right :=
  .other (sort := ValueSort.list) listConsDifferentAppend (by decide)
    consArguments
    consArgumentOrdered

abbrev appendStrict : appendDefinition.StrictDefinition where
  strict
    | Subtype.mk .listNil _ => appendNilRightStrict
    | Subtype.mk .listCons _ => appendConsRightStrict

abbrev appendChecked : CheckedDefinition functionRank appendDefinition where
  strict := appendStrict
  ordered
    | Subtype.mk .listNil _ => appendNilRightOrdered
    | Subtype.mk .listCons _ => appendConsRightOrdered

/-- The generated nullary list constructor as an R term. -/
def nilTerm (V : List Kind) : Term signature V ValueSort.list :=
  Term.apply (signature := signature) (V := V) Symbol.listNil
    (fun index => nomatch index)

/-- The generated binary list constructor as an R term. -/
def consTerm {V : List Kind}
    (head : Term signature V ValueSort.number)
    (tail : Term signature V ValueSort.list) :
    Term signature V ValueSort.list :=
  Term.apply (signature := signature) (V := V) Symbol.listCons
    (fun (index : Fin
        (signature.functionArguments Symbol.listCons).length) =>
    match index with
    | Fin.mk 0 _ => head
    | Fin.mk 1 _ => tail)

/-- The selected append function as an R term. -/
def appendTerm {V : List Kind}
    (left right : Term signature V ValueSort.list) :
    Term signature V ValueSort.list :=
  Term.apply (signature := signature) (V := V) Symbol.append
    (fun (index : Fin
        (signature.functionArguments Symbol.append).length) =>
      match index with
      | Fin.mk 0 _ => left
      | Fin.mk 1 _ => right)

/-- The generated zero constructor as an R term. -/
def zeroTerm (V : List Kind) : Term signature V ValueSort.number :=
  Term.apply (signature := signature) (V := V) Symbol.natZero
    (fun index => nomatch index)

/-- The generated successor constructor as an R term. -/
def successorTerm {V : List Kind}
    (previous : Term signature V ValueSort.number) :
    Term signature V ValueSort.number :=
  Term.apply (signature := signature) (V := V) Symbol.natSucc
    (fun index => Fin.cases previous
      (fun impossible => nomatch impossible) index)

namespace AppendReasoning

theorem subst_appendTerm {V W : List Kind}
    (sigma : Sub signature V W)
    (left right : Term signature V ValueSort.list) :
    Term.subst sigma (appendTerm left right) =
      appendTerm (Term.subst sigma left) (Term.subst sigma right) := by
  unfold appendTerm
  simp only [Term.subst]
  congr 1
  funext index
  cases index with
  | mk value bound =>
      cases value with
      | zero => rfl
      | succ older =>
          cases older with
          | zero => rfl
          | succ impossible =>
              have lengthTwo :
                  (signature.functionArguments Symbol.append).length = 2 :=
                rfl
              rw [lengthTwo] at bound
              omega

theorem subst_nilTerm (V W : List Kind)
    (sigma : Sub signature V W) :
    Term.subst sigma (nilTerm V) = nilTerm W := by
  unfold nilTerm
  simp only [Term.subst]
  congr 1
  funext index
  exact Fin.elim0 index

theorem rename_appendTerm {V W : List Kind} (rho : Ren V W)
    (left right : Term signature V ValueSort.list) :
    Term.rename rho (appendTerm left right) =
      appendTerm (Term.rename rho left) (Term.rename rho right) := by
  unfold appendTerm
  simp only [Term.rename]
  congr 1
  funext index
  cases index with
  | mk value bound =>
      cases value with
      | zero => rfl
      | succ older =>
          cases older with
          | zero => rfl
          | succ impossible =>
              have lengthTwo :
                  (signature.functionArguments Symbol.append).length = 2 :=
                rfl
              rw [lengthTwo] at bound
              omega

theorem rename_consTerm {V W : List Kind} (rho : Ren V W)
    (head : Term signature V ValueSort.number)
    (tail : Term signature V ValueSort.list) :
    Term.rename rho (consTerm head tail) =
      consTerm (Term.rename rho head) (Term.rename rho tail) := by
  unfold consTerm
  simp only [Term.rename]
  congr 1
  funext index
  cases index with
  | mk value bound =>
      cases value with
      | zero => rfl
      | succ older =>
          cases older with
          | zero => rfl
          | succ impossible =>
              have lengthTwo :
                  (signature.functionArguments Symbol.listCons).length = 2 :=
                rfl
              rw [lengthTwo] at bound
              omega

theorem constructorTerm_nil (V : List Kind) :
    Form.constructorTerm (V := V) description Constructor.listNil =
      nilTerm V := by
  unfold Form.constructorTerm nilTerm
  dsimp only
  congr 1
  funext index
  exact Fin.elim0 index

theorem rename_nilTerm {V W : List Kind} (rho : Ren V W) :
    Term.rename rho (nilTerm V) = nilTerm W := by
  unfold nilTerm
  simp only [Term.rename]
  congr 1
  funext index
  exact Fin.elim0 index

theorem subst_consTerm {V W : List Kind}
    (sigma : Sub signature V W)
    (head : Term signature V ValueSort.number)
    (tail : Term signature V ValueSort.list) :
    Term.subst sigma (consTerm head tail) =
      consTerm (Term.subst sigma head) (Term.subst sigma tail) := by
  unfold consTerm
  simp only [Term.subst]
  congr 1
  funext index
  cases index with
  | mk value bound =>
      cases value with
      | zero => rfl
      | succ older =>
          cases older with
          | zero => rfl
          | succ impossible =>
              have lengthTwo :
                  (signature.functionArguments Symbol.listCons).length = 2 :=
                rfl
              rw [lengthTwo] at bound
              omega

/-- A one-hole term context placing the distinguished list at the left of
append. -/
def appendLeftContext {V : List Kind}
    (right : Term signature V ValueSort.list) :
    Term signature (ValueSort.list :: V) ValueSort.list :=
  appendTerm (.var (Var.head (V := V) ValueSort.list))
    (Term.rename (Ren.weaken ValueSort.list) right)

/-- A one-hole term context placing the distinguished list as the tail of a
constructed list. -/
def consTailContext {V : List Kind}
    (head : Term signature V ValueSort.number) :
    Term signature (ValueSort.list :: V) ValueSort.list :=
  consTerm (Term.rename (Ren.weaken ValueSort.list) head)
    (.var (Var.head (V := V) ValueSort.list))

theorem openBinder_appendLeftContext {V : List Kind}
    (value suffix : Term signature V ValueSort.list) :
    Term.openBinder value (appendLeftContext suffix) =
      appendTerm value suffix := by
  unfold Term.openBinder appendLeftContext appendTerm
  simp only [Term.subst]
  congr 1
  funext index
  cases index with
  | mk valueIndex bound =>
      cases valueIndex with
      | zero => rfl
      | succ older =>
          cases older with
          | zero => exact Term.open_weaken ValueSort.list value suffix
          | succ impossible =>
              have lengthTwo :
                  (signature.functionArguments Symbol.append).length = 2 :=
                rfl
              rw [lengthTwo] at bound
              omega

theorem openBinder_consTailContext {V : List Kind}
    (head : Term signature V ValueSort.number)
    (value : Term signature V ValueSort.list) :
    Term.openBinder value (consTailContext head) =
      consTerm head value := by
  unfold Term.openBinder consTailContext consTerm
  simp only [Term.subst]
  congr 1
  funext index
  cases index with
  | mk valueIndex bound =>
      cases valueIndex with
      | zero => exact Term.open_weaken ValueSort.list value head
      | succ older =>
          cases older with
          | zero => rfl
          | succ impossible =>
              have lengthTwo :
                  (signature.functionArguments Symbol.listCons).length = 2 :=
                rfl
              rw [lengthTwo] at bound
              omega

/-- Equality is congruent under a left append argument in the recursive
reasoning judgment. -/
theorem equalityCongrAppendLeft {mode : RMode} {V : List Kind}
    {H : List (Form signature V)}
    {left right suffix : Term signature V ValueSort.list}
    (equality : RecursiveDerives functionRank appendDefinition appendChecked
      mode H (.eq left right)) :
    RecursiveDerives functionRank appendDefinition appendChecked mode H
      (.eq (appendTerm left suffix) (appendTerm right suffix)) := by
  have contextual := RecursiveDerives.eqCongr
    (appendLeftContext suffix) equality
  rw [openBinder_appendLeftContext left suffix,
    openBinder_appendLeftContext right suffix] at contextual
  exact contextual

/-- Equality is congruent under the tail of a list constructor in the
recursive reasoning judgment. -/
theorem equalityCongrConsTail {mode : RMode} {V : List Kind}
    {H : List (Form signature V)}
    (head : Term signature V ValueSort.number)
    {left right : Term signature V ValueSort.list}
    (equality : RecursiveDerives functionRank appendDefinition appendChecked
      mode H (.eq left right)) :
    RecursiveDerives functionRank appendDefinition appendChecked mode H
      (.eq (consTerm head left) (consTerm head right)) := by
  have contextual := RecursiveDerives.eqCongr
    (consTailContext head) equality
  rw [openBinder_consTailContext head left,
    openBinder_consTailContext head right] at contextual
  exact contextual

theorem appendPlan_callTerm_eq {V : List Kind}
    (left right : Term signature V ValueSort.list) :
    appendDefinition.plan.callTerm left
        (fun index => Fin.cases right
          (fun impossible => nomatch impossible) index) =
      appendTerm left right := by
  unfold ArgumentPlan.callTerm ArgumentPlan.callArgument
    appendDefinition appendPlan appendTerm
  congr 1
  funext index
  cases index with
  | mk value bound =>
      cases value with
      | zero => rfl
      | succ older =>
          cases older with
          | zero => rfl
          | succ impossible =>
              have boundEq :
                  (signature.functionArguments appendDefinition.function).length = 2 :=
                rfl
              rw [boundEq] at bound
              omega

abbrev threeListScope : List Kind :=
  [ValueSort.list, ValueSort.list, ValueSort.list]

abbrev newestListTerm : Term signature threeListScope ValueSort.list :=
  .var (Var.head (V := [ValueSort.list, ValueSort.list]) ValueSort.list)

abbrev middleListTerm : Term signature threeListScope ValueSort.list :=
  .var (Var.tail ValueSort.list
    (Var.head (V := [ValueSort.list]) ValueSort.list))

abbrev oldestListTerm : Term signature threeListScope ValueSort.list :=
  .var (Var.tail ValueSort.list
    (Var.tail ValueSort.list
      (Var.head (V := []) ValueSort.list)))

/-- Associativity of append in the outermost list argument. The motive
contains the two inner universal quantifiers, so generated induction gives
the requested quantifier order. -/
def associativityMotive : forall sort : ValueSort,
    Form signature (sort :: []) :=
  fun sort =>
    match sort with
    | .list =>
        .all ValueSort.list
          (.all ValueSort.list
            (.eq
              (appendTerm
                (appendTerm oldestListTerm middleListTerm)
                newestListTerm)
              (appendTerm oldestListTerm
                (appendTerm middleListTerm newestListTerm))))
    | .number =>
        .eq (.var (Var.head (V := []) ValueSort.number))
          (.var (Var.head (V := []) ValueSort.number))

/-- The checked nil equation as the display-level R equality. -/
theorem appendNilRule {mode : RMode} {V : List Kind}
    {H : List (Form signature V)}
    (right : Term signature V ValueSort.list) :
    RecursiveDerives functionRank appendDefinition appendChecked mode H
      (.eq (appendTerm (nilTerm V) right) right) := by
  let parameters : (index : Fin appendPlan.parameterSorts.length) ->
      Term signature V appendPlan.parameterSorts[index] :=
    fun index => Fin.cases right
      (fun impossible => nomatch impossible) index
  have raw : RecursiveDerives functionRank appendDefinition appendChecked mode H
      (appendDefinition.equationInstance nilConstructor
        (fun (index : Fin
          (description.grammar.fields nilConstructor).length) => Fin.elim0 index)
        parameters) :=
    .equationInstance (rank := functionRank) (description := description)
      (definition := appendDefinition) (checked := appendChecked)
      (mode := mode) (V := V) (H := H)
      nilConstructor
      (fun (index : Fin
        (description.grammar.fields nilConstructor).length) => Fin.elim0 index)
      parameters
  rw [FunctionDefinition.equationInstance_eq] at raw
  let sigma := appendDefinition.instanceSub nilConstructor
    (fun (index : Fin
      (description.grammar.fields nilConstructor).length) => Fin.elim0 index)
    parameters
  have parameterSubstitution : forall index,
      Term.subst sigma
          (appendDefinition.parameterTerm nilConstructor index) =
        parameters index := by
    intro index
    change Sub.ofScope
      (description.grammar.fields nilConstructor ++
        appendDefinition.plan.parameterSorts)
      (Sub.appendTerms (description.grammar.fields nilConstructor)
        appendDefinition.plan.parameterSorts
        (fun index => Fin.elim0 index) parameters)
      appendDefinition.plan.parameterSorts[index]
      (Var.under (description.grammar.fields nilConstructor)
        (Var.indexed appendDefinition.plan.parameterSorts index)) = _
    rw [Sub.ofScope_appendTerms_under]
    exact Sub.ofScope_indexed appendDefinition.plan.parameterSorts
      parameters index
  have recursiveSubstitution : Term.subst sigma
      (appendDefinition.recursiveArgumentTerm nilConstructor) =
      nilTerm V := by
    unfold FunctionDefinition.recursiveArgumentTerm
    change Term.subst sigma
        (cast (congrArg
          (Term signature (appendDefinition.fieldScope nilConstructor))
          (rfl : description.resultSort Constructor.listNil = ValueSort.list))
          (Form.constructorTerm (V := appendDefinition.plan.parameterSorts)
            description Constructor.listNil)) = nilTerm V
    rw [Term.subst_cast]
    case same => rfl
    simp only [Form.constructorTerm, Term.subst, nilTerm]
    simp only [constructorFunction]
    have sortEq : signature.functionResult (description.function Constructor.listNil) =
        description.resultSort Constructor.listNil := rfl
    rw [cast_eq (h := congrArg (Term signature V) sortEq)]
    congr 1
    funext index
    exact Fin.elim0 index
  have leftSubstitution : Term.subst sigma
      (appendDefinition.equationLeft nilConstructor) =
      appendTerm (nilTerm V) right := by
    unfold FunctionDefinition.equationLeft
    rw [ArgumentPlan.callTerm_subst]
    change appendDefinition.plan.callTerm
      (Term.subst sigma
        (appendDefinition.recursiveArgumentTerm nilConstructor))
      (fun index => Term.subst sigma
        (appendDefinition.parameterTerm nilConstructor index)) = _
    rw [recursiveSubstitution]
    have parameterAgree : (fun index => Term.subst sigma
          (appendDefinition.parameterTerm nilConstructor index)) =
        (fun index => Fin.cases right
          (fun impossible => nomatch impossible) index) := by
      funext index
      exact parameterSubstitution index
    rw [parameterAgree]
    exact appendPlan_callTerm_eq (nilTerm V) right
  have rightSubstitution : Term.subst sigma appendNilEquation.right = right := by
    change Sub.ofScope
      (description.grammar.fields nilConstructor ++
        appendDefinition.plan.parameterSorts)
      (Sub.appendTerms (description.grammar.fields nilConstructor)
        appendDefinition.plan.parameterSorts
        (fun index => Fin.elim0 index) parameters)
      ValueSort.list appendNilParameter = right
    rw [Sub.ofScope_appendTerms_under]
    change Sub.ofScope appendDefinition.plan.parameterSorts parameters
      ValueSort.list (Var.indexed appendDefinition.plan.parameterSorts 0) = right
    simpa [parameters] using Sub.ofScope_indexed
      appendDefinition.plan.parameterSorts parameters
      (0 : Fin appendDefinition.plan.parameterSorts.length)
  change RecursiveDerives functionRank appendDefinition appendChecked mode H
    (.eq (Term.subst sigma
      (appendDefinition.equationLeft nilConstructor))
      (Term.subst sigma appendNilEquation.right)) at raw
  rw [leftSubstitution, rightSubstitution] at raw
  exact raw

/-- The checked cons equation as the display-level R equality. -/
theorem appendConsRule {mode : RMode} {V : List Kind}
    {H : List (Form signature V)}
    (head : Term signature V ValueSort.number)
    (tail right : Term signature V ValueSort.list) :
    RecursiveDerives functionRank appendDefinition appendChecked mode H
      (.eq
        (appendTerm (consTerm head tail) right)
        (consTerm head (appendTerm tail right))) := by
  let fieldTerms : (index : Fin
      (description.grammar.fields consConstructor).length) ->
      Term signature V (description.grammar.fields consConstructor)[index] :=
    fun index =>
      match index with
      | Fin.mk 0 _ => head
      | Fin.mk 1 _ => tail
  let parameters : (index : Fin appendPlan.parameterSorts.length) ->
      Term signature V appendPlan.parameterSorts[index] :=
    fun index => Fin.cases right
      (fun impossible => nomatch impossible) index
  have raw : RecursiveDerives functionRank appendDefinition appendChecked mode H
      (appendDefinition.equationInstance consConstructor
        fieldTerms parameters) :=
    .equationInstance (rank := functionRank) (description := description)
      (definition := appendDefinition) (checked := appendChecked)
      (mode := mode) (V := V) (H := H)
      consConstructor fieldTerms parameters
  rw [FunctionDefinition.equationInstance_eq] at raw
  let sigma := appendDefinition.instanceSub consConstructor
    fieldTerms parameters
  have parameterSubstitution : forall index,
      Term.subst sigma
          (appendDefinition.parameterTerm consConstructor index) =
        parameters index := by
    intro index
    change Sub.ofScope
      (description.grammar.fields consConstructor ++
        appendDefinition.plan.parameterSorts)
      (Sub.appendTerms (description.grammar.fields consConstructor)
        appendDefinition.plan.parameterSorts fieldTerms parameters)
      appendDefinition.plan.parameterSorts[index]
      (Var.under (description.grammar.fields consConstructor)
        (Var.indexed appendDefinition.plan.parameterSorts index)) = _
    rw [Sub.ofScope_appendTerms_under]
    exact Sub.ofScope_indexed appendDefinition.plan.parameterSorts
      parameters index
  have fieldSubstitution : forall index,
      Sub.ofScope
          (description.grammar.fields consConstructor ++
            appendDefinition.plan.parameterSorts)
          (Sub.appendTerms (description.grammar.fields consConstructor)
            appendDefinition.plan.parameterSorts fieldTerms parameters)
          (description.grammar.fields consConstructor)[index]
          (Var.inPrefix (V := appendDefinition.plan.parameterSorts)
            (description.grammar.fields consConstructor) index) =
        fieldTerms index :=
    fun index => Sub.ofScope_appendTerms_inPrefix
      (V := V) (front := description.grammar.fields consConstructor)
      (back := appendDefinition.plan.parameterSorts)
      (frontTerms := fieldTerms) (backTerms := parameters) index
  have constructorSubstitution : Term.subst sigma
      (Form.constructorTerm (V := appendDefinition.plan.parameterSorts)
        description Constructor.listCons) =
      consTerm head tail := by
    unfold Form.constructorTerm consTerm
    simp only [Term.subst]
    congr 1
    funext index
    cases index with
    | mk value bound =>
        cases value with
        | zero =>
            change Sub.ofScope
              (description.grammar.fields consConstructor ++
                appendDefinition.plan.parameterSorts)
              (Sub.appendTerms (description.grammar.fields consConstructor)
                appendDefinition.plan.parameterSorts fieldTerms parameters)
              ValueSort.number
              (Var.inPrefix (V := appendDefinition.plan.parameterSorts)
                (description.grammar.fields consConstructor)
                (Fin.mk 0 (by decide) : Fin
                  (description.grammar.fields consConstructor).length)) = head
            simpa [fieldTerms] using fieldSubstitution
              (Fin.mk 0 (by decide) : Fin
                (description.grammar.fields consConstructor).length)
        | succ older =>
            cases older with
            | zero =>
                change Sub.ofScope
                  (description.grammar.fields consConstructor ++
                    appendDefinition.plan.parameterSorts)
                  (Sub.appendTerms (description.grammar.fields consConstructor)
                    appendDefinition.plan.parameterSorts fieldTerms parameters)
                  ValueSort.list
                  (Var.inPrefix (V := appendDefinition.plan.parameterSorts)
                    (description.grammar.fields consConstructor)
                    (Fin.mk 1 (by decide) : Fin
                      (description.grammar.fields consConstructor).length)) = tail
                simpa [fieldTerms] using fieldSubstitution
                  (Fin.mk 1 (by decide) : Fin
                    (description.grammar.fields consConstructor).length)
            | succ impossible =>
                have lengthTwo :
                    (description.grammar.fields consConstructor).length = 2 :=
                  rfl
                rw [lengthTwo] at bound
                omega
  have recursiveSubstitution : Term.subst sigma
      (appendDefinition.recursiveArgumentTerm consConstructor) =
      consTerm head tail := by
    unfold FunctionDefinition.recursiveArgumentTerm
    rw [Term.subst_cast]
    case same => rfl
    rw [constructorSubstitution]
    have sortEq : description.resultSort Constructor.listCons =
        appendDefinition.recursiveSort := rfl
    rw [cast_eq (h := congrArg (Term signature V) sortEq)]
  have leftSubstitution : Term.subst sigma
      (appendDefinition.equationLeft consConstructor) =
      appendTerm (consTerm head tail) right := by
    unfold FunctionDefinition.equationLeft
    rw [ArgumentPlan.callTerm_subst]
    change appendDefinition.plan.callTerm
      (Term.subst sigma
        (appendDefinition.recursiveArgumentTerm consConstructor))
      (fun index => Term.subst sigma
        (appendDefinition.parameterTerm consConstructor index)) = _
    rw [recursiveSubstitution]
    have parameterAgree : (fun index => Term.subst sigma
          (appendDefinition.parameterTerm consConstructor index)) =
        (fun index => Fin.cases right
          (fun impossible => nomatch impossible) index) := by
      funext index
      exact parameterSubstitution index
    rw [parameterAgree]
    exact appendPlan_callTerm_eq (consTerm head tail) right
  have rightSubstitution : Term.subst sigma appendConsEquation.right =
      consTerm head (appendTerm tail right) := by
    change Term.subst sigma
      (Term.apply (signature := signature) (V := consScope)
        Symbol.listCons consArguments) =
      consTerm head (appendTerm tail right)
    simp only [Term.subst]
    congr 1
    funext index
    cases index with
    | mk value bound =>
        cases value with
        | zero =>
            change sigma ValueSort.number consHeadEntry = head
            unfold consHeadEntry
            change Sub.ofScope
              (description.grammar.fields consConstructor ++
                appendDefinition.plan.parameterSorts)
              (Sub.appendTerms (description.grammar.fields consConstructor)
                appendDefinition.plan.parameterSorts fieldTerms parameters)
              ValueSort.number
              (Var.inPrefix (V := appendDefinition.plan.parameterSorts)
                (description.grammar.fields consConstructor)
                (Fin.mk 0 (by decide) : Fin
                  (description.grammar.fields consConstructor).length)) = head
            simpa [fieldTerms] using fieldSubstitution
              (Fin.mk 0 (by decide) : Fin
                (description.grammar.fields consConstructor).length)
        | succ older =>
            cases older with
            | zero =>
                change Term.subst sigma
                    (Term.apply (signature := signature) (V := consScope)
                      Symbol.append consAppendArguments) =
                  appendTerm tail right
                simp only [Term.subst, appendTerm]
                congr 1
                funext inner
                cases inner with
                | mk innerValue innerBound =>
                    cases innerValue with
                    | zero =>
                        change sigma ValueSort.list consTailEntry = tail
                        unfold consTailEntry
                        change Sub.ofScope
                          (description.grammar.fields consConstructor ++
                            appendDefinition.plan.parameterSorts)
                          (Sub.appendTerms
                            (description.grammar.fields consConstructor)
                            appendDefinition.plan.parameterSorts fieldTerms
                            parameters)
                          ValueSort.list
                          (Var.inPrefix (V := appendDefinition.plan.parameterSorts)
                            (description.grammar.fields consConstructor)
                            (Fin.mk 1 (by decide) : Fin
                              (description.grammar.fields consConstructor).length)) = tail
                        simpa [fieldTerms] using fieldSubstitution
                          (Fin.mk 1 (by decide) : Fin
                            (description.grammar.fields consConstructor).length)
                    | succ innerOlder =>
                        cases innerOlder with
                        | zero =>
                            change sigma ValueSort.list consParameterEntry = right
                            unfold consParameterEntry
                            change Sub.ofScope
                              (description.grammar.fields consConstructor ++
                                appendDefinition.plan.parameterSorts)
                              (Sub.appendTerms
                                (description.grammar.fields consConstructor)
                                appendDefinition.plan.parameterSorts fieldTerms
                                parameters)
                              ValueSort.list
                              (Var.under
                                (description.grammar.fields consConstructor)
                                (Var.indexed appendDefinition.plan.parameterSorts
                                  (0 : Fin appendDefinition.plan.parameterSorts.length))) = right
                            rw [Sub.ofScope_appendTerms_under]
                            simpa [parameters] using Sub.ofScope_indexed
                              appendDefinition.plan.parameterSorts parameters
                              (0 : Fin appendDefinition.plan.parameterSorts.length)
                        | succ impossible =>
                            have lengthTwo :
                                (signature.functionArguments Symbol.append).length = 2 :=
                              rfl
                            rw [lengthTwo] at innerBound
                            omega
            | succ impossible =>
                have lengthTwo :
                    (signature.functionArguments Symbol.listCons).length = 2 :=
                  rfl
                rw [lengthTwo] at bound
                omega
  change RecursiveDerives functionRank appendDefinition appendChecked mode H
    (.eq (Term.subst sigma
      (appendDefinition.equationLeft consConstructor))
      (Term.subst sigma appendConsEquation.right)) at raw
  rw [leftSubstitution, rightSubstitution] at raw
  exact raw

abbrev twoListScope : List Kind :=
  [ValueSort.list, ValueSort.list]

abbrev twoNewestListTerm : Term signature twoListScope ValueSort.list :=
  .var (Var.indexed twoListScope (Fin.mk 0 (by decide)))

abbrev twoOlderListTerm : Term signature twoListScope ValueSort.list :=
  .var (Var.indexed twoListScope (Fin.mk 1 (by decide)))

def nilAssociativityBody : Form signature twoListScope :=
  .eq
    (appendTerm
      (appendTerm (nilTerm twoListScope) twoOlderListTerm)
      twoNewestListTerm)
    (appendTerm (nilTerm twoListScope)
      (appendTerm twoOlderListTerm twoNewestListTerm))

abbrev nilOpeningSubstitution :
    Sub signature [ValueSort.list] [] :=
  Sub.head ValueSort.list (nilTerm [])

abbrev nilInnerSubstitution :
    Sub signature threeListScope twoListScope :=
  Sub.lift ValueSort.list
    (Sub.lift ValueSort.list nilOpeningSubstitution)

theorem subst_nilOpening_newest :
    Term.subst nilInnerSubstitution newestListTerm =
      Term.var (Var.indexed twoListScope (Fin.mk 0 (by decide))) := by
  rfl

theorem subst_nilOpening_middle :
    Term.subst nilInnerSubstitution middleListTerm =
      twoOlderListTerm := by
  rfl

theorem subst_nilOpening_oldest :
    Term.subst nilInnerSubstitution oldestListTerm =
      nilTerm twoListScope := by
  unfold oldestListTerm Term.subst nilInnerSubstitution nilOpeningSubstitution
    Sub.lift Sub.head
  change Term.rename (Ren.weaken ValueSort.list)
      (Term.rename (Ren.weaken ValueSort.list) (nilTerm [])) =
    nilTerm twoListScope
  rw [rename_nilTerm, rename_nilTerm]

theorem subst_associativityMotive_nil :
    Form.subst nilOpeningSubstitution
        (associativityMotive ValueSort.list) =
      Form.all ValueSort.list
        (Form.all ValueSort.list nilAssociativityBody) := by
  unfold associativityMotive
  change Form.all ValueSort.list
      (Form.all ValueSort.list
        (Form.eq
          (Term.subst nilInnerSubstitution
            (appendTerm
              (appendTerm oldestListTerm middleListTerm)
              newestListTerm))
          (Term.subst nilInnerSubstitution
            (appendTerm oldestListTerm
              (appendTerm middleListTerm newestListTerm))))) =
    Form.all ValueSort.list
      (Form.all ValueSort.list nilAssociativityBody)
  have leftTerm : Term.subst nilInnerSubstitution
        (appendTerm
          (appendTerm oldestListTerm middleListTerm)
          newestListTerm) =
      appendTerm
        (appendTerm (nilTerm twoListScope) twoOlderListTerm)
        (Term.var (Var.indexed twoListScope (Fin.mk 0 (by decide)))) := by
    rw [subst_appendTerm, subst_appendTerm,
      subst_nilOpening_oldest, subst_nilOpening_middle,
      subst_nilOpening_newest]
  have rightTerm : Term.subst nilInnerSubstitution
        (appendTerm oldestListTerm
          (appendTerm middleListTerm newestListTerm)) =
      appendTerm (nilTerm twoListScope)
        (appendTerm twoOlderListTerm
          (Term.var (Var.indexed twoListScope (Fin.mk 0 (by decide))))) := by
    rw [subst_appendTerm, subst_appendTerm,
      subst_nilOpening_oldest, subst_nilOpening_middle,
      subst_nilOpening_newest]
  rw [leftTerm, rightTerm]
  rfl

abbrev consFieldScope : List Kind :=
  description.grammar.fields consConstructor

abbrev consProofScope : List Kind :=
  [ValueSort.list, ValueSort.list, ValueSort.number, ValueSort.list]

abbrev proofNewestListTerm :
    Term signature consProofScope ValueSort.list :=
  .var (Var.indexed consProofScope (Fin.mk 0 (by decide)))

abbrev proofMiddleListTerm :
    Term signature consProofScope ValueSort.list :=
  .var (Var.indexed consProofScope (Fin.mk 1 (by decide)))

abbrev proofHeadTerm :
    Term signature consProofScope ValueSort.number :=
  .var (Var.indexed consProofScope (Fin.mk 2 (by decide)))

abbrev proofTailTerm :
    Term signature consProofScope ValueSort.list :=
  .var (Var.indexed consProofScope (Fin.mk 3 (by decide)))

def tailAssociativityBody : Form signature consProofScope :=
  .eq
    (appendTerm
      (appendTerm proofTailTerm proofMiddleListTerm)
      proofNewestListTerm)
    (appendTerm proofTailTerm
      (appendTerm proofMiddleListTerm proofNewestListTerm))

def consAssociativityBody : Form signature consProofScope :=
  .eq
    (appendTerm
      (appendTerm
        (consTerm proofHeadTerm proofTailTerm)
        proofMiddleListTerm)
      proofNewestListTerm)
    (appendTerm
      (consTerm proofHeadTerm proofTailTerm)
      (appendTerm proofMiddleListTerm proofNewestListTerm))

abbrev tailIHOuterScope : List Kind :=
  ValueSort.list :: consFieldScope

def tailIHBody : Form signature tailIHOuterScope :=
  .all ValueSort.list tailAssociativityBody

def tailIH : Form signature consFieldScope :=
  .all ValueSort.list tailIHBody

def consCaseTarget : Form signature consFieldScope :=
  .all ValueSort.list (.all ValueSort.list consAssociativityBody)

abbrev consFieldTailTerm : Term signature consFieldScope ValueSort.list :=
  .var (Var.inPrefix (V := []) consFieldScope
    (Fin.mk 1 (by decide) : Fin consFieldScope.length))

abbrev consFieldHeadTerm : Term signature consFieldScope ValueSort.number :=
  .var (Var.inPrefix (V := []) consFieldScope
    (Fin.mk 0 (by decide) : Fin consFieldScope.length))

abbrev consFieldConstructed : Term signature consFieldScope ValueSort.list :=
  consTerm consFieldHeadTerm consFieldTailTerm

theorem constructorTerm_cons :
    Form.constructorTerm (V := []) description Constructor.listCons =
      consFieldConstructed := by
  unfold Form.constructorTerm consFieldConstructed consTerm
  dsimp only
  congr 1
  funext index
  cases index with
  | mk value bound =>
      cases value with
      | zero => rfl
      | succ older =>
          cases older with
          | zero => rfl
          | succ impossible =>
              have lengthTwo :
                  (signature.functionArguments Symbol.listCons).length = 2 :=
                rfl
              rw [lengthTwo] at bound
              omega

abbrev tailOpeningSubstitution :
    Sub signature [ValueSort.list] consFieldScope :=
  Sub.ofScope [ValueSort.list]
    (fun index => Fin.cases consFieldTailTerm
      (fun impossible => nomatch impossible) index)

abbrev tailInnerSubstitution :
    Sub signature threeListScope consProofScope :=
  Sub.lift ValueSort.list
    (Sub.lift ValueSort.list tailOpeningSubstitution)

theorem subst_tailOpening_newest :
    Term.subst tailInnerSubstitution newestListTerm =
      proofNewestListTerm := by
  rfl

theorem subst_tailOpening_middle :
    Term.subst tailInnerSubstitution middleListTerm =
      proofMiddleListTerm := by
  rfl

theorem subst_tailOpening_oldest :
    Term.subst tailInnerSubstitution oldestListTerm =
      proofTailTerm := by
  rfl

theorem subst_associativityMotive_tail :
    Form.subst tailOpeningSubstitution
        (associativityMotive ValueSort.list) =
      Form.all ValueSort.list
        (Form.all ValueSort.list tailAssociativityBody) := by
  unfold associativityMotive
  change Form.all ValueSort.list
      (Form.all ValueSort.list
        (Form.eq
          (Term.subst tailInnerSubstitution
            (appendTerm
              (appendTerm oldestListTerm middleListTerm)
              newestListTerm))
          (Term.subst tailInnerSubstitution
            (appendTerm oldestListTerm
              (appendTerm middleListTerm newestListTerm))))) =
    Form.all ValueSort.list
      (Form.all ValueSort.list tailAssociativityBody)
  have leftTerm : Term.subst tailInnerSubstitution
        (appendTerm
          (appendTerm oldestListTerm middleListTerm)
          newestListTerm) =
      appendTerm
        (appendTerm proofTailTerm proofMiddleListTerm)
        proofNewestListTerm := by
    rw [subst_appendTerm, subst_appendTerm,
      subst_tailOpening_newest, subst_tailOpening_middle,
      subst_tailOpening_oldest]
  have rightTerm : Term.subst tailInnerSubstitution
        (appendTerm oldestListTerm
          (appendTerm middleListTerm newestListTerm)) =
      appendTerm proofTailTerm
        (appendTerm proofMiddleListTerm proofNewestListTerm) := by
    rw [subst_appendTerm, subst_appendTerm,
      subst_tailOpening_newest, subst_tailOpening_middle,
      subst_tailOpening_oldest]
  rw [leftTerm, rightTerm]
  rfl

theorem tailIH_is_hypothesis :
    Form.constructorHypothesis description associativityMotive
        Constructor.listCons
        (Fin.mk 1 (by decide) : Fin
          (signature.functionArguments Symbol.listCons).length) =
      tailIH := by
  unfold Form.constructorHypothesis Form.instantiateUnder tailIH
  change Form.openBinder consFieldTailTerm
      (Form.rename (Ren.lift ValueSort.list
        (fun sort entry => Var.under consFieldScope entry))
        (associativityMotive ValueSort.list)) =
    .all ValueSort.list (.all ValueSort.list tailAssociativityBody)
  rw [Form.openBinder_rename_lift]
  have substitutionEq :
      (fun current entry =>
        Sub.head ValueSort.list consFieldTailTerm current
          (Ren.lift ValueSort.list
            (fun sort item => Var.under consFieldScope item)
            current entry)) =
      tailOpeningSubstitution := by
    funext current entry
    cases entry with
    | head _ => rfl
    | tail _ older =>
        exact False.elim (Var.empty current older)
  have pointwise : forall current entry,
      Sub.head ValueSort.list consFieldTailTerm current
          (Ren.lift ValueSort.list
            (fun sort item => Var.under consFieldScope item)
            current entry) =
        tailOpeningSubstitution current entry :=
    fun current entry => congrFun (congrFun substitutionEq current) entry
  have rewritten := Form.subst_congr _ tailOpeningSubstitution
    pointwise (associativityMotive ValueSort.list)
  rw [rewritten, subst_associativityMotive_tail]

def numberIH : Form signature consFieldScope :=
  .eq consFieldHeadTerm consFieldHeadTerm

theorem numberIH_is_hypothesis :
    Form.constructorHypothesis description associativityMotive
        Constructor.listCons
        (Fin.mk 0 (by decide) : Fin
          (signature.functionArguments Symbol.listCons).length) =
      numberIH := by
  rfl

abbrev consOuterSubstitution :
    Sub signature [ValueSort.list] consFieldScope :=
  fun _ entry =>
    match entry with
    | .head _ => consFieldConstructed

theorem subst_consOuter_newest :
    Term.subst
        (Sub.lift ValueSort.list
          (Sub.lift ValueSort.list consOuterSubstitution))
        newestListTerm =
      proofNewestListTerm := by
  rfl

theorem subst_consOuter_middle :
    Term.subst
        (Sub.lift ValueSort.list
          (Sub.lift ValueSort.list consOuterSubstitution))
        middleListTerm =
      proofMiddleListTerm := by
  rfl

theorem subst_consOuter_oldest :
    Term.subst
        (Sub.lift ValueSort.list
          (Sub.lift ValueSort.list consOuterSubstitution))
        oldestListTerm =
      consTerm proofHeadTerm proofTailTerm := by
  simp only [Term.subst, Sub.lift, consOuterSubstitution,
    consFieldConstructed]
  rw [rename_consTerm, rename_consTerm]
  rfl

/-- The displayed successor term for the sole constructor field. -/
def successorFieldTerm :
    Term signature [ValueSort.number] ValueSort.number :=
  .var (Var.head (V := []) ValueSort.number)

theorem constructorTerm_successor :
    Form.constructorTerm (V := []) description Constructor.natSucc =
      successorTerm successorFieldTerm := by
  dsimp only [Form.constructorTerm, successorTerm, successorFieldTerm]
  congr 1
  funext index
  cases index with
  | mk value bound =>
      cases value with
      | zero => rfl
      | succ older => simp at bound

abbrev natSuccSubstitution :
    Sub signature [ValueSort.number] [ValueSort.number] :=
  fun _ entry =>
    match entry with
    | .head _ => successorTerm successorFieldTerm

theorem natSuccInstantiated_eq :
    Form.instantiateUnder [ValueSort.number]
        (Form.constructorTerm (V := []) description Constructor.natSucc)
        (associativityMotive ValueSort.number) =
      .eq
        (successorTerm successorFieldTerm)
        (successorTerm successorFieldTerm) := by
  unfold Form.instantiateUnder
  rw [Form.openBinder_rename_lift]
  have sigma_eq :
      (fun current entry =>
        Sub.head ValueSort.number
            (Form.constructorTerm (V := []) description Constructor.natSucc)
            current
          (Ren.lift ValueSort.number
            (fun current entry => Var.under [ValueSort.number] entry)
            current entry)) = natSuccSubstitution := by
    funext current entry
    cases entry with
    | head _ =>
        rw [constructorTerm_successor]
        rfl
    | tail current older => exact False.elim (Var.empty current older)
  rw [sigma_eq]
  unfold associativityMotive Form.subst Term.subst
  rfl

theorem natZeroAssociativityCase :
    RecursiveDerives functionRank appendDefinition appendChecked .free []
      (Form.inductionCase description associativityMotive Constructor.natZero) := by
  rw [Form.inductionCase_eq]
  change RecursiveDerives functionRank appendDefinition appendChecked .free []
    (Form.instantiateUnder []
      (Form.constructorTerm (V := []) description Constructor.natZero)
      (associativityMotive ValueSort.number))
  unfold Form.instantiateUnder associativityMotive Form.openBinder
  simp only [Form.subst, Form.rename, Term.subst, Term.rename]
  exact RecursiveDerives.eqRefl _

theorem natSuccAssociativityCase :
    RecursiveDerives functionRank appendDefinition appendChecked .free []
      (Form.inductionCase description associativityMotive Constructor.natSucc) := by
  rw [Form.inductionCase_eq]
  simp only [Form.quantifyFields]
  change RecursiveDerives functionRank appendDefinition appendChecked .free []
    (.all ValueSort.number
      (Form.imp
        (Form.constructorHypothesis description associativityMotive
          Constructor.natSucc (0 : Fin 1))
        (Form.instantiateUnder [ValueSort.number]
          (Form.constructorTerm (V := []) description Constructor.natSucc)
          (associativityMotive ValueSort.number))))
  refine RecursiveDerives.allIntro (sort := ValueSort.number)
    (Form.imp
      (Form.constructorHypothesis description associativityMotive
        Constructor.natSucc (0 : Fin 1))
      (Form.instantiateUnder [ValueSort.number]
        (Form.constructorTerm (V := []) description Constructor.natSucc)
        (associativityMotive ValueSort.number))) ?_
  refine RecursiveDerives.impIntro ?_
  rw [natSuccInstantiated_eq]
  exact RecursiveDerives.eqRefl (successorTerm successorFieldTerm)

theorem consInstantiatedTarget_eq :
    Form.instantiateUnder consFieldScope consFieldConstructed
        (associativityMotive ValueSort.list) =
      consCaseTarget := by
  unfold Form.instantiateUnder
  rw [Form.openBinder_rename_lift]
  have sigma_eq :
      (fun current entry =>
        Sub.head ValueSort.list consFieldConstructed current
          (Ren.lift ValueSort.list
            (fun current entry => Var.under consFieldScope entry)
            current entry)) =
        consOuterSubstitution := by
    funext current entry
    cases entry with
    | head _ => rfl
    | tail current older => exact False.elim (Var.empty current older)
  rw [sigma_eq]
  unfold associativityMotive consCaseTarget consAssociativityBody
  simp only [Form.subst]
  simp only [subst_appendTerm]
  rw [subst_consOuter_newest, subst_consOuter_middle,
    subst_consOuter_oldest]

theorem consInductionCase_eq :
    Form.inductionCase description associativityMotive Constructor.listCons =
      .all ValueSort.list
        (.all ValueSort.number
          (.imp numberIH
            (.imp tailIH consCaseTarget))) := by
  rw [Form.inductionCase_eq]
  change Form.quantifyFields consFieldScope
      (((List.finRange
        (signature.functionArguments
          (description.function Constructor.listCons)).length).map
        (fun i => Form.constructorHypothesis description associativityMotive
          Constructor.listCons i)).foldr Form.imp
        (Form.instantiateUnder consFieldScope
          (Form.constructorTerm (V := []) description Constructor.listCons)
          (associativityMotive ValueSort.list))) =
    .all ValueSort.list
      (.all ValueSort.number
        (.imp numberIH
          (.imp tailIH consCaseTarget)))
  rw [constructorTerm_cons]
  rw [consInstantiatedTarget_eq]
  simp only [Form.quantifyFields]
  change Form.all ValueSort.list
      (Form.all ValueSort.number
        (List.foldr Form.imp consCaseTarget
          (List.map
            (fun i => Form.constructorHypothesis description associativityMotive
              Constructor.listCons i)
            (List.finRange 2)))) =
    .all ValueSort.list
      (.all ValueSort.number
        (.imp numberIH
          (.imp tailIH consCaseTarget)))
  simp only [List.finRange_succ, List.finRange_zero, List.map,
    List.foldr]
  have numberZero :
      Form.constructorHypothesis description associativityMotive
          Constructor.listCons (0 : Fin 2) = numberIH :=
    numberIH_is_hypothesis
  have tailSucc :
      Form.constructorHypothesis description associativityMotive
          Constructor.listCons (Fin.succ 0) = tailIH :=
    tailIH_is_hypothesis
  rw [numberZero, tailSucc]

/-- Opening the tail induction hypothesis after two context weakenings gives
the displayed tail associativity equality. -/
theorem tailRenamedApply_eq :
    Form.subst (Sub.head ValueSort.list proofNewestListTerm)
      (Form.subst
        (Sub.lift ValueSort.list
          (Sub.head ValueSort.list proofMiddleListTerm))
        (Form.rename
          (Ren.lift ValueSort.list
            (Ren.lift ValueSort.list (Ren.weaken ValueSort.list)))
          (Form.rename
            (Ren.lift ValueSort.list
              (Ren.lift ValueSort.list (Ren.weaken ValueSort.list)))
            tailAssociativityBody))) =
      tailAssociativityBody := by
  rw [Form.subst_rename]
  rw [Form.subst_rename]
  rw [Form.subst_comp]
  rw [show ((Sub.head ValueSort.list proofNewestListTerm).comp
      (fun current x =>
        Sub.lift ValueSort.list
            (Sub.head ValueSort.list proofMiddleListTerm) current
          (Ren.lift ValueSort.list
              (Ren.lift ValueSort.list (Ren.weaken ValueSort.list)) current
            (Ren.lift ValueSort.list
              (Ren.lift ValueSort.list (Ren.weaken ValueSort.list)) current x))))
      = Sub.identity signature consProofScope from by
    funext current entry
    cases entry with
    | head _ => rfl
    | tail _ first =>
        cases first with
        | head _ => rfl
        | tail _ second =>
            cases second with
            | head _ => rfl
            | tail _ third =>
                cases third with
                | head _ => rfl
                | tail _ fourth => exact False.elim (Var.empty _ fourth)]
  exact Form.subst_identity tailAssociativityBody

theorem nilInductionCase_eq :
    Form.inductionCase description associativityMotive Constructor.listNil =
      .all ValueSort.list (.all ValueSort.list nilAssociativityBody) := by
  rw [Form.inductionCase_eq]
  change Form.quantifyFields []
      (Form.instantiateUnder []
        (Form.constructorTerm description Constructor.listNil)
        (associativityMotive ValueSort.list)) =
    .all ValueSort.list (.all ValueSort.list nilAssociativityBody)
  rw [Form.quantifyFields]
  change Form.openBinder
      (Form.constructorTerm description Constructor.listNil)
      (Form.rename (Ren.lift ValueSort.list (Ren.identity []))
        (associativityMotive ValueSort.list)) =
    .all ValueSort.list (.all ValueSort.list nilAssociativityBody)
  have renamed : Form.rename
        (Ren.lift ValueSort.list (Ren.identity []))
        (associativityMotive ValueSort.list) =
      Form.rename (Ren.identity (ValueSort.list :: []))
        (associativityMotive ValueSort.list) :=
    Form.rename_congr _ _ (Ren.lift_identity ValueSort.list)
      (associativityMotive ValueSort.list)
  rw [renamed, Form.rename_identity]
  rw [constructorTerm_nil []]
  unfold Form.openBinder
  exact subst_associativityMotive_nil

/-- The nil constructor case of append associativity. It follows from two
checked nil equations and equality replacement in R. -/
theorem nilAssociativityCase :
    RecursiveDerives functionRank appendDefinition appendChecked .free []
      (Form.inductionCase description associativityMotive Constructor.listNil) := by
  rw [nilInductionCase_eq]
  refine RecursiveDerives.allIntro (sort := ValueSort.list)
    (.all ValueSort.list nilAssociativityBody) ?_
  refine RecursiveDerives.allIntro (sort := ValueSort.list)
    nilAssociativityBody ?_
  have first := appendNilRule (mode := RMode.free) (V := twoListScope)
    (H := []) twoOlderListTerm
  have left := equalityCongrAppendLeft
    (suffix := twoNewestListTerm) first
  have right := RecursiveDerives.eqSymm
    (appendNilRule (mode := RMode.free) (V := twoListScope) (H := [])
      (appendTerm twoOlderListTerm twoNewestListTerm))
  exact RecursiveDerives.eqTrans left right

/-- The cons constructor case of append associativity. It uses the checked
cons equation, the induction hypothesis on the tail, and only R equality
rules. -/
theorem consAssociativityCase :
    RecursiveDerives functionRank appendDefinition appendChecked .free []
      (Form.inductionCase description associativityMotive Constructor.listCons) := by
  rw [consInductionCase_eq]
  refine RecursiveDerives.allIntro (sort := ValueSort.list)
    (.all ValueSort.number
      (.imp numberIH (.imp tailIH consCaseTarget))) ?_
  refine RecursiveDerives.allIntro (sort := ValueSort.number)
    (.imp numberIH (.imp tailIH consCaseTarget)) ?_
  refine RecursiveDerives.impIntro ?_
  refine RecursiveDerives.impIntro ?_
  change RecursiveDerives functionRank appendDefinition appendChecked .free
    (tailIH :: numberIH :: Form.renameList (Ren.weaken ValueSort.number)
      (Form.renameList (Ren.weaken ValueSort.list) []))
    consCaseTarget
  rw [consCaseTarget]
  refine RecursiveDerives.allIntro (sort := ValueSort.list)
    (.all ValueSort.list consAssociativityBody) ?_
  refine RecursiveDerives.allIntro (sort := ValueSort.list)
    consAssociativityBody ?_
  let H := Form.renameList (Ren.weaken ValueSort.list)
    (Form.renameList (Ren.weaken ValueSort.list)
      (tailIH :: numberIH :: Form.renameList (Ren.weaken ValueSort.number)
        (Form.renameList (Ren.weaken ValueSort.list) [])))
  change RecursiveDerives functionRank appendDefinition appendChecked .free H
    consAssociativityBody
  have tailHyp : RecursiveDerives functionRank appendDefinition appendChecked .free H
      (Form.rename (Ren.weaken ValueSort.list)
        (Form.rename (Ren.weaken ValueSort.list) tailIH)) :=
    RecursiveDerives.hyp (List.Mem.head _)
  have tailMiddle := RecursiveDerives.allElim (body := _)
    proofMiddleListTerm tailHyp
  have tailFact := RecursiveDerives.allElim (body := _)
    proofNewestListTerm tailMiddle
  rw [Form.openBinder, tailRenamedApply_eq] at tailFact
  have consMiddle := appendConsRule (mode := .free)
    (V := consProofScope) (H := H)
    proofHeadTerm proofTailTerm proofMiddleListTerm
  have firstStep := equalityCongrAppendLeft (mode := .free)
    (V := consProofScope) (H := H) (suffix := proofNewestListTerm)
    consMiddle
  have consOuter := appendConsRule (mode := .free)
    (V := consProofScope) (H := H)
    proofHeadTerm (appendTerm proofTailTerm proofMiddleListTerm)
    proofNewestListTerm
  have first := RecursiveDerives.eqTrans firstStep consOuter
  have middleStep := equalityCongrConsTail (mode := .free)
    (V := consProofScope) (H := H) proofHeadTerm tailFact
  have finalCons := appendConsRule (mode := .free)
    (V := consProofScope) (H := H)
    proofHeadTerm proofTailTerm
    (appendTerm proofMiddleListTerm proofNewestListTerm)
  have finalStep := RecursiveDerives.eqSymm finalCons
  exact RecursiveDerives.eqTrans
    (RecursiveDerives.eqTrans first middleStep) finalStep

/-- Append is associative in R. The proof is structural induction on the
first list. Every constructor case is supplied. -/
theorem appendAssociativity :
    RecursiveDerives functionRank appendDefinition appendChecked .free []
      (.all ValueSort.list (associativityMotive ValueSort.list)) := by
  refine RecursiveDerives.induct (mode := .free) (V := []) (H := [])
    associativityMotive ?_ ValueSort.list
  intro constructor
  cases constructor with
  | natZero => exact natZeroAssociativityCase
  | natSucc => exact natSuccAssociativityCase
  | listNil => exact nilAssociativityCase
  | listCons => exact consAssociativityCase

end AppendReasoning

/-- The public motive used by the checked associativity theorem. -/
abbrev associativityMotive : forall sort : ValueSort,
    Form signature (sort :: []) :=
  AppendReasoning.associativityMotive

/-- Public entry point for the checked R proof of append associativity. -/
theorem appendAssociativity :
    RecursiveDerives functionRank appendDefinition appendChecked .free []
      (.all ValueSort.list
        (associativityMotive ValueSort.list)) :=
  AppendReasoning.appendAssociativity

abbrev appendHelpers : appendDefinition.Helpers where
  interpret
    | .natZero, _, _ => zero
    | .natSucc, _, arguments => successor (arguments 0)
    | .listNil, _, _ => nil
    | .listCons, _, arguments => cons (arguments 0) (arguments 1)
    | .length, _, _ => zero
    | .append, different, _ => False.elim (different rfl)
    | .maxCombine, _, _ => zero
    | .maximum, _, _ => zero

abbrev singleParameterEnv (value : Code ValueSort.list) :
    TreeEnv description.grammar appendDefinition.plan.parameterSorts :=
  TreeEnv.ofValues (grammar := description.grammar)
    appendDefinition.plan.parameterSorts
    (fun index => Fin.cases value
      (fun impossible => nomatch impossible) index)

/-- The static argument of append is carried unchanged to its recursive
call. -/
theorem appendNextParameters (head : Code ValueSort.number)
    (tail right : Code ValueSort.list)
    (recursive : FunctionDefinition.RecursiveCall appendDefinition
      consConstructor) :
    TreeEnv.ofValues (grammar := description.grammar)
        appendDefinition.plan.parameterSorts (fun index =>
          let argument := appendDefinition.plan.parameterArgument index
          let value := FunctionDefinition.evaluateStrict
            appendDefinition appendHelpers
            (consAppendArgumentStrict argument) recursive
            (TreeEnv.extendPrefix
              (description.grammar.fields consConstructor)
              (fun index =>
                match index with
                | Fin.mk 0 _ => head
                | Fin.mk 1 _ => tail)
              (singleParameterEnv right))
          cast (congrArg (Data.Tree description.grammar)
            (appendDefinition.plan.role_sorted argument index
              (appendDefinition.plan.role_parameter index))) value) =
      singleParameterEnv right := by
  apply TreeEnv.ofValues_congr
  intro index
  have indexZero :
      index = (0 : Fin appendDefinition.plan.parameterSorts.length) := by
    apply Fin.ext
    have indexBound := index.isLt
    have parameterLength :
        appendDefinition.plan.parameterSorts.length = 1 := rfl
    omega
  subst index
  dsimp only
  rw [consAppendArgumentStrict_parameter_eq]
  change cast _ (FunctionDefinition.evaluateStrict
      appendDefinition appendHelpers
      (FunctionDefinition.StrictBody.var
        (definition := appendDefinition)
        (constructor := consConstructor) consParameterEntry)
      recursive (TreeEnv.extendPrefix
        (description.grammar.fields consConstructor)
        (fun index =>
          match index with
          | Fin.mk 0 _ => head
          | Fin.mk 1 _ => tail)
        (singleParameterEnv right))) = right
  rw [FunctionDefinition.evaluateStrict_var]
  rw [cast_eq]
  simp [consParameterEntry, Var.under, Var.indexed,
    TreeEnv.extendPrefix, TreeEnv.extend, singleParameterEnv,
    TreeEnv.ofValues]

def append (left right : Code ValueSort.list) : Code ValueSort.list :=
  appendDefinition.run appendStrict appendHelpers
    (singleParameterEnv right) left

theorem append_nil (right : Code ValueSort.list) : append nil right = right := by
  rw [append, FunctionDefinition.run_node]
  change FunctionDefinition.evaluateStrict
    (definition := appendDefinition) (constructor := nilConstructor)
    appendHelpers
    (FunctionDefinition.StrictBody.var
      (definition := appendDefinition)
      (constructor := nilConstructor)
      appendNilParameter) _ _ = right
  rw [FunctionDefinition.evaluateStrict_var]
  simp [appendNilParameter, Var.under, Var.indexed,
    singleParameterEnv, TreeEnv.ofValues, TreeEnv.extendPrefix]

theorem append_cons (head : Code ValueSort.number)
    (tail right : Code ValueSort.list) :
    append (cons head tail) right =
      cons head (append tail right) := by
  rw [append, FunctionDefinition.run_node]
  change FunctionDefinition.evaluateStrict
    (definition := appendDefinition) (constructor := consConstructor)
    appendHelpers
    (term := Term.apply Symbol.listCons consArguments)
    (FunctionDefinition.StrictBody.other
      (definition := appendDefinition)
      (constructor := consConstructor)
      (symbol := Symbol.listCons)
      listConsDifferentAppend consArguments consOuterArgumentStrict) _ _ =
    cons head (append tail right)
  rw [FunctionDefinition.evaluateStrict_other]
  simp only [appendHelpers, consOuterArgumentStrict]
  let recursive : FunctionDefinition.RecursiveCall appendDefinition
      consConstructor :=
    fun newParameters index childSort =>
      let child : Data.Tree description.grammar
          (description.grammar.fields consConstructor)[index] :=
        match index with
        | Fin.mk 0 _ => head
        | Fin.mk 1 _ => tail
      appendDefinition.runWith appendStrict appendHelpers
        (cast (congrArg (Data.Tree description.grammar) childSort) child)
        rfl newParameters
  let environment := TreeEnv.extendPrefix
    (description.grammar.fields consConstructor)
    (fun index =>
      match index with
      | Fin.mk 0 _ => head
      | Fin.mk 1 _ => tail)
    (singleParameterEnv right)
  change cons
    (appendDefinition.evaluateStrict appendHelpers
      consHeadArgumentStrict recursive environment)
    (appendDefinition.evaluateStrict appendHelpers
      consRecursiveArgumentStrict recursive environment) =
    cons head (append tail right)
  rw [FunctionDefinition.evaluateStrict_var]
  rw [FunctionDefinition.evaluateStrict_self]
  change cons head
    (recursive
      (TreeEnv.ofValues (grammar := description.grammar)
        appendDefinition.plan.parameterSorts (fun index =>
          let argument := appendDefinition.plan.parameterArgument index
          let value := FunctionDefinition.evaluateStrict
            appendDefinition appendHelpers
            (consAppendArgumentStrict argument) recursive environment
          cast (congrArg (Data.Tree description.grammar)
            (appendDefinition.plan.role_sorted argument index
              (appendDefinition.plan.role_parameter index))) value))
      (Fin.mk 1 (by decide)) rfl) =
    cons head (append tail right)
  let next := appendNextParameters head tail right recursive
  have runAgree := congrArg
    (fun nextParameters =>
      appendDefinition.runWith appendStrict appendHelpers
        tail rfl nextParameters)
    next
  apply congrArg (cons head)
  rw [append]
  exact runAgree

end Logic.Reasoning.ListRecursionExamples
