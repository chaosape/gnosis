import Logic.Reasoning.Declarations.Recursion

/-! Total evaluation of checked terminating definitions on generated finite
trees. Evaluation descends on the selected argument. The strict-call proof
identifies the exact constructor field used by every recursive call. -/

namespace Logic.Reasoning

variable {S : Type} {signature : Signature S}

abbrev TreeEnv (grammar : Data.Grammar S) (scope : List S) : Type :=
  (sort : S) -> Var scope sort -> Data.Tree grammar sort

namespace TreeEnv

variable {grammar : Data.Grammar S}

def extend {V : List S} {sort : S}
    (environment : TreeEnv grammar V) (value : Data.Tree grammar sort) :
    TreeEnv grammar (sort :: V) :=
  fun current entry =>
    match entry with
    | .head _ => value
    | .tail _ older => environment current older

/-- Forget a displayed prefix, retaining the environment of older variables. -/
def underPrefix {V : List S} (pre : List S)
    (environment : TreeEnv grammar (pre ++ V)) : TreeEnv grammar V :=
  fun sort entry => environment sort (Var.under pre entry)

/-- Extend an environment with values for a displayed prefix. -/
def extendPrefix {V : List S} : (pre : List S) ->
    ((index : Fin pre.length) -> Data.Tree grammar pre[index]) ->
    TreeEnv grammar V -> TreeEnv grammar (pre ++ V)
  | [], _, environment => environment
  | _ :: rest, values, environment =>
      extend
        (extendPrefix rest (fun index => values index.succ) environment)
        (values 0)

/-- Build an environment from values at every variable position. -/
def ofValues : (scope : List S) ->
    ((index : Fin scope.length) -> Data.Tree grammar scope[index]) ->
    TreeEnv grammar scope
  | [], _ => fun _ entry => nomatch entry
  | _ :: rest, values => fun current entry =>
      match entry with
      | .head _ => values 0
      | .tail _ older =>
          ofValues rest (fun index => values index.succ) current older

theorem ofValues_congr :
    forall (scope : List S)
      (left right : (index : Fin scope.length) ->
        Data.Tree grammar scope[index]),
      (forall index, left index = right index) ->
        ofValues (grammar := grammar) scope left =
          ofValues scope right := by
  intro scope
  induction scope with
  | nil =>
      intro left right agree
      funext current entry
      nomatch entry
  | cons sort rest induction =>
      intro left right agree
      funext current entry
      cases entry with
      | head _ => exact agree 0
      | tail _ older =>
          exact congrFun (congrFun
            (induction (fun index => left index.succ)
              (fun index => right index.succ)
              (fun index => agree index.succ)) current) older

end TreeEnv

/-- Recursion over generated trees that retains both the immediate children
and their recursively computed values. Unlike the proof recursor, this
definition is accepted by Lean's executable code generator. -/
def TreeElim (grammar : Data.Grammar S) (Motive : S -> Type)
    (step : forall {sort : S} (constructor : grammar.Constructor sort)
      (_children : (index : Fin (grammar.fields constructor).length) ->
        Data.Tree grammar (grammar.fields constructor)[index]),
      ((index : Fin (grammar.fields constructor).length) ->
        Motive (grammar.fields constructor)[index]) -> Motive sort) :
    {sort : S} -> Data.Tree grammar sort -> Motive sort
  | _, .node constructor children =>
      step constructor children
        (fun index => TreeElim grammar Motive step (children index))

namespace FunctionDefinition

variable {description : DataDescription S signature}
variable (definition : FunctionDefinition description)

/-- Interpretations supplied for functions other than the defined function.
Equality with the selected function is excluded explicitly. -/
structure Helpers where
  interpret : (symbol : signature.Function) ->
    ((symbol = definition.function) -> False) ->
    ((index : Fin (signature.functionArguments symbol).length) ->
      Data.Tree description.grammar
        (signature.functionArguments symbol)[index]) ->
    Data.Tree description.grammar (signature.functionResult symbol)

/-- Callback used by recursive calls: new parameter values, the child field
position, and the proof that this field has the recursive result sort. -/
abbrev RecursiveCall (constructor : description.ConstructorAt
    definition.recursiveSort) : Type :=
  TreeEnv description.grammar definition.plan.parameterSorts ->
  (index : Fin (description.grammar.fields constructor).length) ->
  (description.grammar.fields constructor)[index] = definition.recursiveSort ->
  Data.Tree description.grammar (signature.functionResult definition.function)

/-- Evaluate one checked equation body. Calls to the defined function use
the supplied callback on the constructor child named by the strictness
proof. Ordinary calls use their supplied helper interpretation. -/
def evaluateStrict {constructor : description.ConstructorAt
      definition.recursiveSort}
    (helpers : Helpers definition) :
    {sort : S} ->
    {term : Term signature (definition.fieldScope constructor) sort} ->
    definition.StrictBody term ->
    RecursiveCall definition constructor ->
    TreeEnv description.grammar (definition.fieldScope constructor) ->
    Data.Tree description.grammar sort
  | _, _, .var entry, _, environment => environment _ entry
  | _, _, .other different arguments argumentsStrict, recursive, environment =>
      helpers.interpret _ different (fun index =>
        evaluateStrict helpers
          (argumentsStrict index)
          recursive environment)
  | _, _, .self arguments argumentsStrict recursiveChild, recursive, environment =>
      let parameterValues : (index : Fin
          definition.plan.parameterSorts.length) ->
          Data.Tree description.grammar
            definition.plan.parameterSorts[index] := fun index =>
        let argument := definition.plan.parameterArgument index
        let value := evaluateStrict helpers
          (argumentsStrict argument) recursive environment
        cast (congrArg (Data.Tree description.grammar)
          (definition.plan.role_sorted argument index
            (definition.plan.role_parameter index))) value
      recursive (TreeEnv.ofValues (grammar := description.grammar)
        definition.plan.parameterSorts parameterValues)
        recursiveChild.index recursiveChild.sameSort

/-- Evaluation of a variable equation body returns its environment entry. -/
theorem evaluateStrict_var
    {constructor : description.ConstructorAt definition.recursiveSort}
    (helpers : Helpers definition) {sort : S}
    (entry : Var (definition.fieldScope constructor) sort)
    (recursive : RecursiveCall definition constructor)
    (environment : TreeEnv description.grammar
      (definition.fieldScope constructor)) :
    evaluateStrict definition (term := Term.var entry) helpers (.var entry)
        recursive environment =
      environment sort entry := rfl

/-- Evaluation of an ordinary helper call evaluates every premise and invokes
the supplied helper interpretation. -/
theorem evaluateStrict_other
    {constructor : description.ConstructorAt definition.recursiveSort}
    (helpers : Helpers definition) {symbol : signature.Function}
    (different : (symbol = definition.function) -> False)
    (arguments : (index : Fin (signature.functionArguments symbol).length) ->
      Term signature (definition.fieldScope constructor)
        (signature.functionArguments symbol)[index])
    (argumentsStrict : forall index,
      definition.StrictBody (arguments index))
    (recursive : RecursiveCall definition constructor)
    (environment : TreeEnv description.grammar
      (definition.fieldScope constructor)) :
    evaluateStrict definition
        (term := Term.apply symbol arguments) helpers
        (.other different arguments argumentsStrict)
        recursive environment =
      helpers.interpret symbol different (fun index =>
        evaluateStrict definition helpers (argumentsStrict index)
          recursive environment) := rfl

/-- Evaluation of a recursive call applies its callback to the selected
constructor child and to the evaluated static arguments. -/
theorem evaluateStrict_self
    {constructor : description.ConstructorAt definition.recursiveSort}
    (helpers : Helpers definition)
    (arguments : (index : Fin
      (signature.functionArguments definition.function).length) ->
      Term signature (definition.fieldScope constructor)
        (signature.functionArguments definition.function)[index])
    (argumentsStrict : forall index,
      definition.StrictBody (arguments index))
    (recursiveChild : definition.DirectChild constructor
      (arguments definition.plan.recursiveArgument))
    (recursive : RecursiveCall definition constructor)
    (environment : TreeEnv description.grammar
      (definition.fieldScope constructor)) :
    evaluateStrict definition
        (term := Term.apply definition.function arguments) helpers
        (.self arguments argumentsStrict recursiveChild)
        recursive environment =
      recursive
        (TreeEnv.ofValues (grammar := description.grammar)
          definition.plan.parameterSorts (fun index =>
            let argument := definition.plan.parameterArgument index
            let value := evaluateStrict definition helpers
              (argumentsStrict argument) recursive environment
            cast (congrArg (Data.Tree description.grammar)
              (definition.plan.role_sorted argument index
                (definition.plan.role_parameter index))) value))
        recursiveChild.index recursiveChild.sameSort := rfl

/-- Two callbacks that agree on every parameter environment, child position,
and recursive-sort proof give the same equation value. -/
theorem evaluateStrict_congr
    {constructor : description.ConstructorAt definition.recursiveSort}
    (helpers : Helpers definition) :
    forall {sort : S}
      {term : Term signature (definition.fieldScope constructor) sort}
      (strict : definition.StrictBody term),
      forall (left right : RecursiveCall definition constructor)
        (environment : TreeEnv description.grammar
          (definition.fieldScope constructor)),
        (forall parameters index sameSort,
          left parameters index sameSort =
            right parameters index sameSort) ->
        evaluateStrict (definition := definition) helpers strict left environment =
          evaluateStrict (definition := definition) helpers strict right environment := by
  intro sort term strict
  induction strict with
  | var entry =>
      intro left right environment agree
      rfl
  | other different arguments argumentsStrict induction =>
      intro left right environment agree
      simp only [evaluateStrict]
      apply congrArg (helpers.interpret _ different)
      funext index
      exact induction index left right environment agree
  | self arguments argumentsStrict recursiveChild induction =>
      intro left right environment agree
      simp only [evaluateStrict]
      have environmentAgree :
          TreeEnv.ofValues (grammar := description.grammar)
            definition.plan.parameterSorts
              (fun index =>
                let argument := definition.plan.parameterArgument index
                let value := evaluateStrict (definition := definition) helpers
                  (argumentsStrict argument) left environment
                cast (congrArg (Data.Tree description.grammar)
                  (definition.plan.role_sorted argument index
                    (definition.plan.role_parameter index))) value) =
            TreeEnv.ofValues (grammar := description.grammar)
              definition.plan.parameterSorts
              (fun index =>
                let argument := definition.plan.parameterArgument index
                let value := evaluateStrict (definition := definition) helpers
                  (argumentsStrict argument) right environment
                cast (congrArg (Data.Tree description.grammar)
                  (definition.plan.role_sorted argument index
                    (definition.plan.role_parameter index))) value) := by
        apply TreeEnv.ofValues_congr
        intro index
        simp only
        rw [induction (definition.plan.parameterArgument index)
          left right environment agree]
      rw [environmentAgree]
      exact agree _ recursiveChild.index recursiveChild.sameSort

/-- Evaluate a checked definition with an explicit guard that proves its
ordinary equation bodies satisfy structural recursion. -/
def runWith (checked : definition.StrictDefinition)
    (helpers : Helpers definition)
    {sort : S} (tree : Data.Tree description.grammar sort)
    (same : sort = definition.recursiveSort)
    (parameters : TreeEnv description.grammar definition.plan.parameterSorts) :
    Data.Tree description.grammar (signature.functionResult definition.function) :=
  TreeElim description.grammar
    (fun current =>
      current = definition.recursiveSort ->
      TreeEnv description.grammar definition.plan.parameterSorts ->
      Data.Tree description.grammar (signature.functionResult definition.function))
    (fun constructor children induction => by
      intro same parameters
      cases same
      let environment := TreeEnv.extendPrefix
        (description.grammar.fields constructor) children parameters
      let recursive : RecursiveCall definition constructor :=
        fun newParameters index childSort =>
          induction index childSort newParameters
      exact evaluateStrict definition
        (term := (definition.equation constructor).right)
        helpers (checked.strict constructor)
        recursive environment)
    tree same parameters

/-- Evaluation on the selected recursive sort. -/
def run (checked : definition.StrictDefinition)
    (helpers : Helpers definition)
    (parameters : TreeEnv description.grammar definition.plan.parameterSorts) :
    Data.Tree description.grammar definition.recursiveSort ->
      Data.Tree description.grammar (signature.functionResult definition.function) :=
  fun tree => runWith definition checked helpers tree rfl parameters

/-- `run` is invariant under casting a tree along an equality of its sort. -/
theorem run_cast (checked : definition.StrictDefinition)
    (helpers : Helpers definition)
    {sort : S} (tree : Data.Tree description.grammar sort)
    (same : sort = definition.recursiveSort)
    (parameters : TreeEnv description.grammar definition.plan.parameterSorts) :
    run definition checked helpers parameters
        (cast (congrArg (Data.Tree description.grammar) same) tree) =
      runWith definition checked helpers tree same parameters := by
  cases same
  rfl

/-- The value at every selected-sort node follows its checked equation. -/
theorem run_node (checked : definition.StrictDefinition)
    (helpers : Helpers definition)
    (parameters : TreeEnv description.grammar definition.plan.parameterSorts)
    (constructor : description.ConstructorAt definition.recursiveSort)
    (children : (index : Fin
        (description.grammar.fields constructor).length) ->
      Data.Tree description.grammar
        (description.grammar.fields constructor)[index]) :
    run definition checked helpers parameters (.node constructor children) =
      evaluateStrict definition
        (term := (definition.equation constructor).right)
        helpers (checked.strict constructor)
        (fun newParameters index childSort =>
          runWith definition checked helpers (children index) childSort
            newParameters)
        (TreeEnv.extendPrefix (description.grammar.fields constructor)
          children parameters) := by
  rfl

/-- Evaluation is total on every generated finite tree. -/
theorem run_total (checked : definition.StrictDefinition)
    (helpers : Helpers definition)
    (parameters : TreeEnv description.grammar definition.plan.parameterSorts)
    (tree : Data.Tree description.grammar definition.recursiveSort) :
    exists result : Data.Tree description.grammar
        (signature.functionResult definition.function),
      run definition checked helpers parameters tree = result :=
  Exists.intro (run definition checked helpers parameters tree) rfl

/-- A candidate evaluator satisfies the displayed equations when its value at
each constructor node is the evaluated equation body. -/
def SatisfiesEquations (checked : definition.StrictDefinition)
    (helpers : Helpers definition)
    (candidate :
      TreeEnv description.grammar definition.plan.parameterSorts ->
      Data.Tree description.grammar definition.recursiveSort ->
      Data.Tree description.grammar
        (signature.functionResult definition.function)) : Prop :=
  forall (parameters : TreeEnv description.grammar
      definition.plan.parameterSorts)
    (constructor : description.ConstructorAt definition.recursiveSort)
    (children : (index : Fin
        (description.grammar.fields constructor).length) ->
      Data.Tree description.grammar
        (description.grammar.fields constructor)[index]),
    candidate parameters (.node constructor children) =
      evaluateStrict definition
        (term := (definition.equation constructor).right)
        helpers (checked.strict constructor)
        (fun newParameters index childSort =>
          candidate newParameters
            (cast (congrArg (Data.Tree description.grammar) childSort)
              (children index)))
        (TreeEnv.extendPrefix (description.grammar.fields constructor)
          children parameters)

theorem run_satisfies (checked : definition.StrictDefinition)
    (helpers : Helpers definition) :
    definition.SatisfiesEquations checked helpers
      (run definition checked helpers) := by
  intro parameters constructor children
  rw [run_node]
  apply evaluateStrict_congr
  intro newParameters index childSort
  exact (run_cast (description := description) definition checked helpers
    (children index) childSort newParameters).symm

/-- Every function satisfying the displayed equations agrees with `run` on
all generated finite inputs. -/
theorem unique (checked : definition.StrictDefinition)
    (helpers : Helpers definition)
    (candidate :
      TreeEnv description.grammar definition.plan.parameterSorts ->
      Data.Tree description.grammar definition.recursiveSort ->
      Data.Tree description.grammar
        (signature.functionResult definition.function))
    (satisfies : definition.SatisfiesEquations checked helpers candidate) :
    forall (tree : Data.Tree description.grammar definition.recursiveSort)
      (parameters : TreeEnv description.grammar
        definition.plan.parameterSorts),
      candidate parameters tree =
        run definition checked helpers parameters tree := by
  let property : (sort : S) -> Data.Tree description.grammar sort -> Prop :=
    fun sort tree =>
      forall (same : sort = definition.recursiveSort)
        (parameters : TreeEnv description.grammar
          definition.plan.parameterSorts),
        candidate parameters
            (cast (congrArg (Data.Tree description.grammar) same) tree) =
          runWith definition checked helpers tree same parameters
  suffices all : forall (sort : S)
      (tree : Data.Tree description.grammar sort), property sort tree by
    intro tree parameters
    exact all definition.recursiveSort tree rfl parameters
  intro sort tree
  induction tree using Data.Tree.rec with
  | node constructor children induction =>
      intro same parameters
      cases same
      change candidate parameters
          (Data.Tree.node constructor children) =
        runWith definition checked helpers
          (Data.Tree.node constructor children) rfl parameters
      rw [satisfies parameters constructor children]
      simp only [runWith, TreeElim]
      apply evaluateStrict_congr
      intro newParameters index childSort
      exact induction index childSort newParameters

end FunctionDefinition

end Logic.Reasoning
