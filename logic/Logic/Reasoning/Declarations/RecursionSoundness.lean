import Logic.Reasoning.Declarations.RecursionTheory
import Logic.Reasoning.GeneratedSoundness

/-! Soundness of the checked equation rule. A recursive realization links
the model interpretation of the selected function to its total evaluator.
No model law mentions derivability. -/

namespace Logic.Reasoning

variable {S : Type} {signature : Signature S}

namespace Env

variable {model : KripkeModel S signature}

/-- The unique environment in the empty scope. -/
def empty (model : KripkeModel S signature) : Env model [] :=
  fun sort entry => False.elim (Var.empty sort entry)

/-- Build a reasoning environment directly from values for every displayed
variable position. This differs from `extendPrefix`, which extends an older
environment and therefore introduces an append at the end of the scope. -/
def ofValues : (scope : List S) ->
    ((index : Fin scope.length) -> model.Carrier scope[index]) ->
    Env model scope
  | [], _ => fun _ entry => nomatch entry
  | _ :: rest, values => fun current entry =>
      match entry with
      | .head _ => values 0
      | .tail _ older =>
          ofValues rest (fun index => values index.succ) current older

theorem ofValues_cons (sort : S) (rest : List S)
    (values : (index : Fin (sort :: rest).length) ->
      model.Carrier (sort :: rest)[index]) :
    ofValues (sort :: rest) values =
      Env.extend (ofValues rest (fun index => values index.succ)) (values 0) := by
  funext current entry
  cases entry <;> rfl

end Env

namespace TreeEnv

variable {V : List S}

/-- Convert a generated-tree environment to a reasoning environment through
the inverse half of a data realization. -/
def toModel {description : DataDescription S signature}
    {model : KripkeModel S signature}
    (realized : DataRealization description model)
    (environment : TreeEnv description.grammar V) : Env model V :=
  fun sort entry => (realized.carrierEquiv sort).invFun (environment sort entry)

theorem ofValues_indexed {grammar : Data.Grammar S} :
    forall (scope : List S)
    (values : (index : Fin scope.length) ->
      Data.Tree grammar scope[index]) (index : Fin scope.length),
    ofValues (grammar := grammar) scope values scope[index]
        (Var.indexed scope index) = values index := by
  intro scope
  induction scope with
  | nil =>
      intro values index
      exact Fin.elim0 index
  | cons sort rest induction =>
      intro values index
      refine Fin.cases ?zero ?succ index
      case zero => rfl
      case succ =>
          intro index
          exact induction (fun older => values older.succ) index

theorem extendPrefix_inPrefix {grammar : Data.Grammar S} :
    forall (pre : List S)
    (values : (index : Fin pre.length) ->
      Data.Tree grammar pre[index])
    (environment : TreeEnv grammar V) (index : Fin pre.length),
    extendPrefix pre values environment pre[index]
        (Var.inPrefix (V := V) pre index) = values index := by
  intro pre
  induction pre with
  | nil =>
      intro values environment index
      exact Fin.elim0 index
  | cons sort rest induction =>
      intro values environment index
      refine Fin.cases ?zero ?succ index
      case zero => rfl
      case succ =>
          intro older
          exact induction (fun current => values current.succ)
            environment older

theorem toModel_ofValues {description : DataDescription S signature}
    {model : KripkeModel S signature}
    (realized : DataRealization description model) :
    forall (scope : List S)
      (values : (index : Fin scope.length) -> model.Carrier scope[index]),
      toModel realized (ofValues (grammar := description.grammar) scope
        (fun index =>
          (realized.carrierEquiv scope[index]).toFun (values index))) =
        Env.ofValues scope values := by
  intro scope
  induction scope with
  | nil =>
      intro values
      funext sort entry
      nomatch entry
  | cons sort rest induction =>
      intro values
      funext current entry
      cases entry with
      | head _ =>
          change (realized.carrierEquiv sort).invFun
            ((realized.carrierEquiv sort).toFun (values 0)) = values 0
          exact (realized.carrierEquiv sort).left_inv (values 0)
      | tail _ older =>
          change toModel realized
              (ofValues (grammar := description.grammar) rest
                (fun index =>
                  (realized.carrierEquiv rest[index]).toFun
                    (values index.succ))) current older =
            Env.ofValues rest (fun index => values index.succ) current older
          exact congrFun (congrFun
            (induction (fun index => values index.succ)) current) older

/-- Substituting all constructor fields and static parameters agrees with
extending the realized tree environment by the values of those terms. -/
theorem subst_ofScope_appendTerms {description : DataDescription S signature}
    {model : KripkeModel S signature}
    (realized : DataRealization description model) :
    forall {V : List S} (front back : List S)
      (frontTerms : (index : Fin front.length) ->
        Term signature V front[index])
      (backTerms : (index : Fin back.length) ->
        Term signature V back[index]) (environment : Env model V),
      Env.subst
          (Sub.ofScope (front ++ back)
            (Sub.appendTerms front back frontTerms backTerms))
          environment =
        toModel realized
          (extendPrefix front
            (fun index => (realized.carrierEquiv front[index]).toFun
              (Term.eval environment (frontTerms index)))
            (fun sort entry => (realized.carrierEquiv sort).toFun
              (Term.eval environment
                (Sub.ofScope back backTerms sort entry)))) := by
  intro V front
  induction front with
  | nil =>
      intro back frontTerms backTerms environment
      funext sort entry
      change Term.eval environment (Sub.ofScope back backTerms sort entry) =
        (realized.carrierEquiv sort).invFun
          ((realized.carrierEquiv sort).toFun
            (Term.eval environment
              (Sub.ofScope back backTerms sort entry)))
      exact ((realized.carrierEquiv sort).left_inv _).symm
  | cons sort rest induction =>
      intro back frontTerms backTerms environment
      funext current entry
      cases entry with
      | head _ =>
          change Term.eval environment (frontTerms 0) =
            (realized.carrierEquiv sort).invFun
              ((realized.carrierEquiv sort).toFun
                (Term.eval environment (frontTerms 0)))
          exact ((realized.carrierEquiv sort).left_inv _).symm
      | tail _ older =>
          change Term.eval environment
              (Sub.ofScope (rest ++ back)
                (Sub.appendTerms rest back
                  (fun index => frontTerms index.succ) backTerms)
                current older) =
            toModel realized
              (extendPrefix rest
                (fun index =>
                  (realized.carrierEquiv rest[index]).toFun
                    (Term.eval environment (frontTerms index.succ)))
                (fun current entry =>
                  (realized.carrierEquiv current).toFun
                    (Term.eval environment
                      (Sub.ofScope back backTerms current entry))))
              current older
          exact congrFun (congrFun
            (induction back (fun index => frontTerms index.succ)
              backTerms environment) current) older

/-- Reconstruct a tree environment from its displayed field prefix and the
environment obtained by forgetting that prefix. -/
theorem extendPrefix_underPrefix {grammar : Data.Grammar S} :
    forall (pre : List S)
      (environment : TreeEnv grammar (pre ++ V)),
      extendPrefix pre
          (fun index => environment pre[index]
            (Var.inPrefix (V := V) pre index))
          (underPrefix pre environment) = environment := by
  intro pre
  induction pre with
  | nil =>
      intro environment
      rfl
  | cons sort rest induction =>
      intro environment
      funext current entry
      let tailEnvironment : TreeEnv grammar (rest ++ V) :=
        fun current older => environment current (.tail sort older)
      have tailResult := congrFun (congrFun
        (induction tailEnvironment) current)
      cases entry with
      | head _ => rfl
      | tail _ older =>
          change extendPrefix rest
              (fun index => tailEnvironment rest[index]
                (Var.inPrefix (V := V) rest index))
              (underPrefix rest tailEnvironment) current older =
            environment current (.tail sort older)
          exact tailResult older

/-- Forgetting a newly supplied prefix recovers the older environment. -/
theorem underPrefix_extendPrefix {grammar : Data.Grammar S} :
    forall {V : List S} (pre : List S)
      (values : (index : Fin pre.length) -> Data.Tree grammar pre[index])
      (environment : TreeEnv grammar V),
      underPrefix pre (extendPrefix pre values environment) = environment := by
  intro V pre
  induction pre with
  | nil =>
      intro values environment
      rfl
  | cons sort rest induction =>
      intro values environment
      funext current entry
      change extendPrefix rest (fun index => values index.succ)
          environment current (Var.under rest entry) =
        environment current entry
      exact congrFun (congrFun
        (induction (fun index => values index.succ) environment)
        current) entry

end TreeEnv

namespace FunctionDefinition

variable {description : DataDescription S signature}
variable (definition : FunctionDefinition description)

/-- Interpret every ordinary helper call by the model's fixed function
interpretation, transporting concrete values back to generated trees. -/
def modelHelpers {model : KripkeModel S signature}
    (realized : DataRealization description model) : Helpers definition where
  interpret symbol _ arguments :=
    (realized.carrierEquiv (signature.functionResult symbol)).toFun
      (model.functionInterpretation symbol (fun index =>
        (realized.carrierEquiv
          (signature.functionArguments symbol)[index]).invFun
            (arguments index)))

theorem carrierEquiv_cast_inv {model : KripkeModel S signature}
    (realized : DataRealization description model)
    {left right : S} (same : left = right)
    (tree : Data.Tree description.grammar left) :
    (realized.carrierEquiv right).invFun
        (cast (congrArg (Data.Tree description.grammar) same) tree) =
      cast (congrArg model.Carrier same)
        ((realized.carrierEquiv left).invFun tree) := by
  cases same
  rfl

theorem carrierEquiv_cast_to {model : KripkeModel S signature}
    (realized : DataRealization description model)
    {left right : S} (same : left = right)
    (value : model.Carrier left) :
    (realized.carrierEquiv right).toFun
        (cast (congrArg model.Carrier same) value) =
      cast (congrArg (Data.Tree description.grammar) same)
        ((realized.carrierEquiv left).toFun value) := by
  cases same
  rfl

theorem termEvalCast {model : KripkeModel S signature} {scope : List S}
    {left right : S} (same : left = right) (environment : Env model scope)
    (term : Term signature scope left) :
    Term.eval environment
        (cast (congrArg (Term signature scope) same) term) =
      cast (congrArg model.Carrier same) (Term.eval environment term) := by
  cases same
  rfl

theorem cast_symm_cast {A : S -> Type} {left right : S}
    (same : left = right) (value : A right) :
    cast (congrArg A same) (cast (congrArg A same.symm) value) = value := by
  cases same
  rfl

theorem cast_constructor_node
    {description : DataDescription S signature}
    {value : description.Constructor} {sort : S}
    (same : description.resultSort value = sort)
    (children : (index : Fin
      (signature.functionArguments (description.function value)).length) ->
        Data.Tree description.grammar
          (signature.functionArguments (description.function value))[index]) :
    cast (congrArg (Data.Tree description.grammar) same)
        (Data.Tree.node
          ({ val := value, property := rfl } :
            description.ConstructorAt (description.resultSort value))
          children) =
      Data.Tree.node
        ({ val := value, property := same } :
          description.ConstructorAt sort) children := by
  cases same
  rfl

/-- A recursive realization makes each checked equation true in the model.
It contains only agreement with total evaluation and no logical proof. -/
structure EquationRealization (model : KripkeModel S signature) : Type where
  checked : definition.StrictDefinition
  data : DataRealization description model
  call_agrees : forall
    (arguments : (index : Fin
      (signature.functionArguments definition.function).length) ->
        model.Carrier (signature.functionArguments definition.function)[index])
    (recursiveTree : Data.Tree description.grammar definition.recursiveSort)
    (parameters : TreeEnv description.grammar definition.plan.parameterSorts),
    (cast (congrArg model.Carrier definition.plan.recursive_sort)
        (arguments definition.plan.recursiveArgument) =
      (data.carrierEquiv definition.recursiveSort).invFun recursiveTree) ->
    (forall (parameter : Fin definition.plan.parameterSorts.length),
      cast (congrArg model.Carrier
          (definition.plan.role_sorted
            (definition.plan.parameterArgument parameter) parameter
            (definition.plan.role_parameter parameter)))
          (arguments (definition.plan.parameterArgument parameter)) =
        (data.carrierEquiv definition.plan.parameterSorts[parameter]).invFun
          (parameters definition.plan.parameterSorts[parameter]
            (Var.indexed definition.plan.parameterSorts parameter))) ->
    (data.carrierEquiv (signature.functionResult definition.function)).toFun
        (model.functionInterpretation definition.function arguments) =
      definition.run checked (definition.modelHelpers data) parameters
        recursiveTree

/-- Evaluating the displayed left side of an equation agrees with total
evaluation. This follows from function agreement, constructor realization,
and the argument plan. It is not a separate realization assumption. -/
theorem equationLeft_eval {model : KripkeModel S signature}
    (equationRealized : definition.EquationRealization model)
    (constructor : description.ConstructorAt definition.recursiveSort)
    (children : (index : Fin
      (description.grammar.fields constructor).length) ->
        Data.Tree description.grammar
          (description.grammar.fields constructor)[index])
    (parameters : TreeEnv description.grammar definition.plan.parameterSorts) :
    Term.eval
        (TreeEnv.toModel equationRealized.data
          (TreeEnv.extendPrefix (description.grammar.fields constructor)
            children parameters))
        (definition.equationLeft constructor) =
      (equationRealized.data.carrierEquiv
        (signature.functionResult definition.function)).invFun
        (definition.run equationRealized.checked
          (definition.modelHelpers equationRealized.data) parameters
          (Data.Tree.node constructor children)) := by
  let fields := description.grammar.fields constructor
  let trees := TreeEnv.extendPrefix fields children parameters
  let environment := TreeEnv.toModel equationRealized.data trees
  let cterm := Form.constructorTerm (V := definition.plan.parameterSorts)
    description constructor.val
  let cvalue := Term.eval environment cterm
  let nodeResult : Data.Tree description.grammar
      (description.resultSort constructor.val) :=
    Data.Tree.node
      ({ val := constructor.val, property := rfl } :
        description.ConstructorAt
          (description.resultSort constructor.val))
      children
  have fieldLookup : forall index,
      environment fields[index] (Var.inPrefix
        (V := definition.plan.parameterSorts) fields index) =
        (equationRealized.data.carrierEquiv fields[index]).invFun
          (children index) := by
    intro index
    change (equationRealized.data.carrierEquiv fields[index]).invFun
        (trees fields[index] (Var.inPrefix
          (V := definition.plan.parameterSorts) fields index)) = _
    dsimp only [trees]
    rw [TreeEnv.extendPrefix_inPrefix]
  let fieldValues : (index : Fin
      (signature.functionArguments
        (description.function constructor.val)).length) ->
      model.Carrier (signature.functionArguments
        (description.function constructor.val))[index] :=
    fun index => (equationRealized.data.carrierEquiv
      (description.grammar.fields constructor)[index]).invFun
        (children index)
  have cvalueAgreement : cvalue =
      model.functionInterpretation
        (description.function constructor.val) fieldValues := by
    exact Term.eval_constructorTerm description constructor.val environment
      fieldValues fieldLookup
  have constructorAgreement :
      (equationRealized.data.carrierEquiv
        (description.resultSort constructor.val)).toFun cvalue =
        nodeResult := by
    have agreement := equationRealized.data.constructor_agrees
      constructor.val fieldValues
    have childValues :
        (fun index => (equationRealized.data.carrierEquiv
          (signature.functionArguments
            (description.function constructor.val))[index]).toFun
              (fieldValues index)) = children := by
      funext index
      exact (equationRealized.data.carrierEquiv
        (description.grammar.fields constructor)[index]).right_inv
          (children index)
    rw [childValues, <- cvalueAgreement] at agreement
    exact agreement
  have castNode :
      cast (congrArg (Data.Tree description.grammar)
        constructor.property) nodeResult =
        Data.Tree.node constructor children := by
    exact cast_constructor_node constructor.property children
  have recursiveValue :
      cast (congrArg model.Carrier constructor.property) cvalue =
        (equationRealized.data.carrierEquiv
          definition.recursiveSort).invFun
          (Data.Tree.node constructor children) := by
    have toFunAgree :
        (equationRealized.data.carrierEquiv
            definition.recursiveSort).toFun
            (cast (congrArg model.Carrier constructor.property) cvalue) =
          (equationRealized.data.carrierEquiv
            definition.recursiveSort).toFun
            ((equationRealized.data.carrierEquiv
              definition.recursiveSort).invFun
              (Data.Tree.node constructor children)) := by
      calc
        (equationRealized.data.carrierEquiv
            definition.recursiveSort).toFun
            (cast (congrArg model.Carrier constructor.property) cvalue) =
          cast (congrArg (Data.Tree description.grammar)
            constructor.property)
            ((equationRealized.data.carrierEquiv
              (description.resultSort constructor.val)).toFun cvalue) :=
          carrierEquiv_cast_to equationRealized.data constructor.property cvalue
        _ = cast (congrArg (Data.Tree description.grammar)
              constructor.property) nodeResult := by
          rw [constructorAgreement]
        _ = Data.Tree.node constructor children := castNode
        _ = (equationRealized.data.carrierEquiv
              definition.recursiveSort).toFun
              ((equationRealized.data.carrierEquiv
                definition.recursiveSort).invFun
                (Data.Tree.node constructor children)) := by
          rw [(equationRealized.data.carrierEquiv
            definition.recursiveSort).right_inv]
    have canceled := congrArg
      (equationRealized.data.carrierEquiv
        definition.recursiveSort).invFun toFunAgree
    simpa [(equationRealized.data.carrierEquiv
      definition.recursiveSort).left_inv] using canceled
  let callArguments : forall (index : Fin
      (signature.functionArguments definition.function).length),
      model.Carrier (signature.functionArguments definition.function)[index] :=
    fun index =>
      Term.eval environment
        (definition.plan.callArgument
          (definition.recursiveArgumentTerm constructor)
          (definition.parameterTerm constructor) index)
  have leftEvaluation :
      Term.eval environment (definition.equationLeft constructor) =
        model.functionInterpretation definition.function callArguments := by
    rfl
  have recursiveAgree :
      cast (congrArg model.Carrier definition.plan.recursive_sort)
          (callArguments definition.plan.recursiveArgument) =
        (equationRealized.data.carrierEquiv
          definition.recursiveSort).invFun
          (Data.Tree.node constructor children) := by
    have callAtRecursive :
        callArguments definition.plan.recursiveArgument =
          cast (congrArg model.Carrier
            definition.plan.recursive_sort.symm)
            (cast (congrArg model.Carrier constructor.property) cvalue) := by
      dsimp only [callArguments, ArgumentPlan.callArgument]
      split
      case h_1 parameter selected =>
        cases (selected.symm.trans definition.plan.role_recursive)
      case h_2 selected =>
        rw [termEvalCast (model := model)
          (scope := definition.fieldScope constructor)
          (left := definition.recursiveSort)
          (right := (signature.functionArguments definition.function)[
            definition.plan.recursiveArgument])
          (same := definition.plan.recursive_sort.symm)]
        congr 1
        dsimp only [FunctionDefinition.recursiveArgumentTerm, cvalue, cterm]
        rw [termEvalCast (model := model)
          (scope := definition.fieldScope constructor)
          (left := description.resultSort constructor.val)
          (right := definition.recursiveSort)
          (same := constructor.property)]
    rw [callAtRecursive]
    exact (cast_symm_cast (A := model.Carrier)
      definition.plan.recursive_sort
      (cast (congrArg model.Carrier constructor.property) cvalue)).trans
        recursiveValue
  have parameterAgree : forall
      (parameter : Fin definition.plan.parameterSorts.length),
      cast (congrArg model.Carrier
          (definition.plan.role_sorted
            (definition.plan.parameterArgument parameter) parameter
            (definition.plan.role_parameter parameter)))
          (callArguments (definition.plan.parameterArgument parameter)) =
        (equationRealized.data.carrierEquiv
          definition.plan.parameterSorts[parameter]).invFun
          (parameters definition.plan.parameterSorts[parameter]
            (Var.indexed definition.plan.parameterSorts parameter)) := by
    intro parameter
    dsimp only [callArguments, ArgumentPlan.callArgument]
    split
    case h_1 selectedParameter selected =>
      have sameParameter : selectedParameter = parameter :=
        Option.some.inj
          (selected.symm.trans (definition.plan.role_parameter parameter))
      subst selectedParameter
      rw [termEvalCast (model := model)
        (scope := definition.fieldScope constructor)
        (left := definition.plan.parameterSorts[parameter])
        (right := (signature.functionArguments definition.function)[
          definition.plan.parameterArgument parameter])
        (same := (definition.plan.role_sorted
          (definition.plan.parameterArgument parameter) parameter
          (definition.plan.role_parameter parameter)).symm)]
      rw [cast_symm_cast (A := model.Carrier)
        (definition.plan.role_sorted
          (definition.plan.parameterArgument parameter) parameter
          (definition.plan.role_parameter parameter))
        (Term.eval environment
          (definition.parameterTerm constructor parameter))]
      dsimp only [FunctionDefinition.parameterTerm]
      rw [Term.eval_var]
      change (equationRealized.data.carrierEquiv
          definition.plan.parameterSorts[parameter]).invFun
          (trees definition.plan.parameterSorts[parameter]
            (Var.under fields
              (Var.indexed definition.plan.parameterSorts parameter))) = _
      rw [<- TreeEnv.underPrefix_extendPrefix
        (grammar := description.grammar)
        fields children parameters]
      rfl
    case h_2 selected =>
      have contradiction :
          (none : Option (Fin definition.plan.parameterSorts.length)) =
            some parameter := selected.symm.trans
              (definition.plan.role_parameter parameter)
      cases contradiction
  have functionAgree := equationRealized.call_agrees callArguments
    (Data.Tree.node constructor children) parameters recursiveAgree parameterAgree
  calc
    Term.eval environment (definition.equationLeft constructor) =
        (equationRealized.data.carrierEquiv
          (signature.functionResult definition.function)).invFun
            ((equationRealized.data.carrierEquiv
              (signature.functionResult definition.function)).toFun
                (Term.eval environment
                  (definition.equationLeft constructor))) :=
      ((equationRealized.data.carrierEquiv
        (signature.functionResult definition.function)).left_inv _).symm
    _ = (equationRealized.data.carrierEquiv
          (signature.functionResult definition.function)).invFun
            ((equationRealized.data.carrierEquiv
              (signature.functionResult definition.function)).toFun
                (model.functionInterpretation definition.function callArguments)) := by
      rw [leftEvaluation]
    _ = (equationRealized.data.carrierEquiv
          (signature.functionResult definition.function)).invFun
            (definition.run equationRealized.checked
              (definition.modelHelpers equationRealized.data) parameters
              (Data.Tree.node constructor children)) := by
      rw [functionAgree]

/-- Evaluating a strict equation body in a reasoning environment agrees
with total tree evaluation at every call, including calls on direct
constructor children. -/
theorem eval_evaluateStrict {model : KripkeModel S signature}
    (equationRealized : definition.EquationRealization model)
    {constructor : description.ConstructorAt definition.recursiveSort}
    (children : (index : Fin
      (description.grammar.fields constructor).length) ->
        Data.Tree description.grammar
          (description.grammar.fields constructor)[index]) :
    forall {sort : S}
      {term : Term signature (definition.fieldScope constructor) sort}
      (strict : definition.StrictBody (constructor := constructor) term)
      (recursive : RecursiveCall definition constructor)
      (environment : TreeEnv description.grammar
        (definition.fieldScope constructor))
      (_environmentMatches : forall
        (index : Fin (description.grammar.fields constructor).length),
        environment (description.grammar.fields constructor)[index]
            (Var.inPrefix (V := definition.plan.parameterSorts)
              (description.grammar.fields constructor) index) =
          children index),
      (forall (parameters : TreeEnv description.grammar
          definition.plan.parameterSorts)
        (index : Fin (description.grammar.fields constructor).length)
        (childSort : (description.grammar.fields constructor)[index] =
          definition.recursiveSort),
        recursive parameters index childSort =
          runWith definition equationRealized.checked
            (definition.modelHelpers equationRealized.data)
            (children index) childSort parameters) ->
      Term.eval (TreeEnv.toModel equationRealized.data environment) term =
        (equationRealized.data.carrierEquiv sort).invFun
          (evaluateStrict definition (definition.modelHelpers equationRealized.data)
            strict recursive environment) := by
  intro sort term strict
  induction strict with
  | var entry =>
      intro recursive environment _environmentMatches recursiveAgrees
      rfl
  | other different arguments argumentsStrict induction =>
      intro recursive environment _environmentMatches recursiveAgrees
      rename_i symbol
      dsimp only [Term.eval, evaluateStrict, TreeEnv.toModel,
        FunctionDefinition.modelHelpers]
      have argumentValues :
          (fun index => Term.eval (TreeEnv.toModel equationRealized.data environment)
              (arguments index)) =
          (fun index =>
            (equationRealized.data.carrierEquiv
              (signature.functionArguments symbol)[index]).invFun
              (evaluateStrict definition (definition.modelHelpers equationRealized.data)
                (argumentsStrict index) recursive environment)) := by
        funext index
        exact induction index recursive environment _environmentMatches
          recursiveAgrees
      change model.functionInterpretation symbol
          (fun index => Term.eval (TreeEnv.toModel equationRealized.data environment)
            (arguments index)) =
        (equationRealized.data.carrierEquiv
          (signature.functionResult symbol)).invFun
          ((equationRealized.data.carrierEquiv
            (signature.functionResult symbol)).toFun
              (model.functionInterpretation symbol (fun index =>
                (equationRealized.data.carrierEquiv
                  (signature.functionArguments symbol)[index]).invFun
                    (evaluateStrict definition
                      (definition.modelHelpers equationRealized.data)
                      (argumentsStrict index) recursive environment))))
      rw [argumentValues]
      exact (equationRealized.data.carrierEquiv
        (signature.functionResult symbol)).left_inv _ |> Eq.symm
  | self arguments argumentsStrict recursiveChild induction =>
      intro recursive environment environmentMatches recursiveAgrees
      simp only [Term.eval, evaluateStrict]
      let childIndex := recursiveChild.index
      let childSame := recursiveChild.sameSort
      let childTermEqual := recursiveChild.term_eq
      let childTree : Data.Tree description.grammar definition.recursiveSort :=
        cast (congrArg (Data.Tree description.grammar) childSame)
          (children childIndex)
      let helpers := definition.modelHelpers equationRealized.data
      let parameterValues : (parameter : Fin
          definition.plan.parameterSorts.length) ->
          Data.Tree description.grammar
            definition.plan.parameterSorts[parameter] := fun parameter =>
        let argument := definition.plan.parameterArgument parameter
        let value := evaluateStrict definition helpers
          (argumentsStrict argument) recursive environment
        cast (congrArg (Data.Tree description.grammar)
          (definition.plan.role_sorted argument parameter
            (definition.plan.role_parameter parameter))) value
      let parameterEnvironment := TreeEnv.ofValues
        (grammar := description.grammar)
        definition.plan.parameterSorts parameterValues
      have recursiveAgree :
          cast (congrArg model.Carrier definition.plan.recursive_sort)
              (Term.eval (TreeEnv.toModel equationRealized.data environment)
                (arguments definition.plan.recursiveArgument)) =
            (equationRealized.data.carrierEquiv definition.recursiveSort).invFun
              childTree := by
        have recursiveTermEqual :
            Term.eval (TreeEnv.toModel equationRealized.data environment)
                (arguments definition.plan.recursiveArgument) =
              Term.eval (TreeEnv.toModel equationRealized.data environment)
                (cast (congrArg
                  (Term signature (definition.fieldScope constructor))
                  (childSame.trans
                    definition.plan.recursive_sort.symm))
                  (.var (Var.inPrefix (V := definition.plan.parameterSorts)
                    (description.grammar.fields constructor)
                    childIndex))) :=
          congrArg (Term.eval (TreeEnv.toModel equationRealized.data environment))
            childTermEqual
        rw [recursiveTermEqual, termEvalCast
          (model := model) (scope := definition.fieldScope constructor)
          (left := (description.grammar.fields constructor)[childIndex])
          (right := (signature.functionArguments definition.function)[
            definition.plan.recursiveArgument])
          (same := childSame.trans definition.plan.recursive_sort.symm)]
        simp only [TreeEnv.toModel, Term.eval]
        have proofEqual :
            (childSame.trans
                definition.plan.recursive_sort.symm).trans
              definition.plan.recursive_sort = childSame :=
          Subsingleton.elim _ _
        calc
          cast (congrArg model.Carrier definition.plan.recursive_sort)
              (cast (congrArg model.Carrier
                (childSame.trans
                  definition.plan.recursive_sort.symm))
                ((equationRealized.data.carrierEquiv
                  (description.grammar.fields constructor)[childIndex]).invFun
                    (environment
                      (description.grammar.fields constructor)[childIndex]
                      (Var.inPrefix (V := definition.plan.parameterSorts)
                        (description.grammar.fields constructor)
                        childIndex)))) =
            cast (congrArg model.Carrier
              ((childSame.trans
                  definition.plan.recursive_sort.symm).trans
                definition.plan.recursive_sort))
              ((equationRealized.data.carrierEquiv
                (description.grammar.fields constructor)[childIndex]).invFun
                  (environment
                    (description.grammar.fields constructor)[childIndex]
                    (Var.inPrefix (V := definition.plan.parameterSorts)
                      (description.grammar.fields constructor)
                      childIndex))) :=
            (cast_trans_apply (A := model.Carrier)
              (left := definition.plan.recursive_sort)
              (right := childSame.trans
                definition.plan.recursive_sort.symm) _).symm
          _ = cast (congrArg model.Carrier childSame)
              ((equationRealized.data.carrierEquiv
                (description.grammar.fields constructor)[childIndex]).invFun
                  (environment
                    (description.grammar.fields constructor)[childIndex]
                    (Var.inPrefix (V := definition.plan.parameterSorts)
                      (description.grammar.fields constructor)
                      childIndex))) := by
            rw [proofEqual]
          _ = _ := by
            rw [environmentMatches childIndex]
            exact (carrierEquiv_cast_inv equationRealized.data childSame
              (children childIndex)).symm
      have parameterAgree :
          forall (parameter : Fin definition.plan.parameterSorts.length),
            cast (congrArg model.Carrier
              (definition.plan.role_sorted
                (definition.plan.parameterArgument parameter) parameter
                (definition.plan.role_parameter parameter)))
              (Term.eval (TreeEnv.toModel equationRealized.data environment)
                (arguments (definition.plan.parameterArgument parameter))) =
              (equationRealized.data.carrierEquiv
                definition.plan.parameterSorts[parameter]).invFun
                (parameterEnvironment
                  definition.plan.parameterSorts[parameter]
                  (Var.indexed definition.plan.parameterSorts parameter)) := by
        intro parameter
        rw [induction (definition.plan.parameterArgument parameter)
          recursive environment environmentMatches recursiveAgrees]
        change cast (congrArg model.Carrier
            (definition.plan.role_sorted
              (definition.plan.parameterArgument parameter) parameter
              (definition.plan.role_parameter parameter)))
            ((equationRealized.data.carrierEquiv
              (signature.functionArguments definition.function)[
                definition.plan.parameterArgument parameter]).invFun
              (evaluateStrict definition helpers
                (argumentsStrict (definition.plan.parameterArgument parameter))
                recursive environment)) = _
        rw [<- carrierEquiv_cast_inv equationRealized.data
          (definition.plan.role_sorted
            (definition.plan.parameterArgument parameter) parameter
            (definition.plan.role_parameter parameter))]
        congr 1
        exact (TreeEnv.ofValues_indexed definition.plan.parameterSorts
          parameterValues parameter).symm
      have functionAgrees := equationRealized.call_agrees
        (fun index => Term.eval (TreeEnv.toModel equationRealized.data environment)
          (arguments index))
        childTree
        parameterEnvironment recursiveAgree parameterAgree
      rw [run_cast definition equationRealized.checked
        (definition.modelHelpers equationRealized.data)
        (children childIndex) childSame parameterEnvironment] at functionAgrees
      rw [recursiveAgrees parameterEnvironment childIndex childSame]
      exact ((equationRealized.data.carrierEquiv
        (signature.functionResult definition.function)).left_inv _).symm.trans
          (congrArg _ functionAgrees)

/-- Forcing a closed universal prefix is exactly forcing its body under
every assignment to the displayed positions at every future world. -/
theorem forces_quantifyEquation {model : KripkeModel S signature} :
    forall (scope : List S) (body : Form signature scope)
      (world : model.frame.World),
      Form.Forces model world
          (Env.empty model)
          (FunctionDefinition.quantifyEquation scope body) <->
        forall future, model.frame.le world future ->
          forall values : (index : Fin scope.length) ->
            model.Carrier scope[index],
            Form.Forces model future (Env.ofValues scope values) body := by
  intro scope
  induction scope with
  | nil =>
      intro body world
      constructor
      case mp =>
        intro holds future order values
        exact Form.forces_mono body world future
          (Env.ofValues [] values) order
          ((Form.forces_env_congr (Env.empty model) (Env.ofValues [] values) (by
            intro sort entry
            exact False.elim (Var.empty sort entry)) world body).mp holds)
      case mpr =>
        intro holds
        exact ((Form.forces_env_congr (Env.empty model)
          (Env.ofValues [] (fun index => Fin.elim0 index))
          (by
            intro sort entry
            exact False.elim (Var.empty sort entry))
          world body).mpr
            (holds world (model.frame.refl world)
              (fun index => Fin.elim0 index)))
  | cons sort rest induction =>
      intro body world
      change Form.Forces model world
          (Env.empty model)
          (FunctionDefinition.quantifyEquation rest (.all sort body)) <-> _
      rw [induction (.all sort body) world]
      constructor
      case mp =>
        intro holds future order values
        have allHolds := holds world (model.frame.refl world)
          (fun index => values index.succ)
        rw [Env.ofValues_cons]
        exact allHolds future order (values 0)
      case mpr =>
        intro holds future order valuesRest
        intro later laterOrder value
        let allValues : (index : Fin (sort :: rest).length) ->
            model.Carrier (sort :: rest)[index] :=
          fun index => Fin.cases value (fun older => valuesRest older) index
        have laterHolds := holds later (model.frame.trans order laterOrder) allValues
        rw [Env.ofValues_cons] at laterHolds
        exact laterHolds

/-- The displayed equality of one equation holds under every realization
whose model function agrees with its total evaluator on equation calls. -/
theorem forces_equationBody {model : KripkeModel S signature}
    (equationRealized : definition.EquationRealization model)
    (constructor : description.ConstructorAt definition.recursiveSort)
    (children : (index : Fin
      (description.grammar.fields constructor).length) ->
        Data.Tree description.grammar
          (description.grammar.fields constructor)[index])
    (parameters : TreeEnv description.grammar definition.plan.parameterSorts)
    (world : model.frame.World) :
    Form.Forces model world
      (TreeEnv.toModel equationRealized.data
        (TreeEnv.extendPrefix (description.grammar.fields constructor)
          children parameters))
      (definition.equationBody constructor) := by
  let fieldEnvironment := TreeEnv.extendPrefix
    (description.grammar.fields constructor) children parameters
  let helpers := definition.modelHelpers equationRealized.data
  let recursive : RecursiveCall definition constructor :=
    fun newParameters index childSort =>
      runWith definition equationRealized.checked helpers
        (children index) childSort newParameters
  have leftEvaluation :
      Term.eval (TreeEnv.toModel equationRealized.data fieldEnvironment)
          (definition.equationLeft constructor) =
        (equationRealized.data.carrierEquiv
          (signature.functionResult definition.function)).invFun
          (definition.run equationRealized.checked helpers parameters
            (Data.Tree.node constructor children)) := by
    exact equationLeft_eval definition equationRealized constructor children
      parameters
  have rightEvaluation :
      Term.eval (TreeEnv.toModel equationRealized.data fieldEnvironment)
          (definition.equation constructor).right =
        (equationRealized.data.carrierEquiv
          (signature.functionResult definition.function)).invFun
          (definition.run equationRealized.checked helpers parameters
            (Data.Tree.node constructor children)) := by
    have evaluation := eval_evaluateStrict definition equationRealized
      children (equationRealized.checked.strict constructor)
      recursive fieldEnvironment
      (by
        intro index
        exact TreeEnv.extendPrefix_inPrefix
          (description.grammar.fields constructor) children parameters index)
      (by
        intro newParameters index childSort
        rfl)
    have runStep := definition.run_node equationRealized.checked helpers
      parameters constructor children
    exact evaluation.trans (congrArg _ runStep.symm)
  rw [FunctionDefinition.equationBody]
  change Term.eval (TreeEnv.toModel equationRealized.data fieldEnvironment)
      (definition.equationLeft constructor) =
    Term.eval (TreeEnv.toModel equationRealized.data fieldEnvironment)
      (definition.equation constructor).right
  exact leftEvaluation.trans rightEvaluation.symm

/-- A closed constructor equation is forced in every recursive realization. -/
theorem equationFormula_forces {model : KripkeModel S signature}
    (equationRealized : definition.EquationRealization model)
    (constructor : description.ConstructorAt definition.recursiveSort)
    (world : model.frame.World) :
    Form.Forces model world (Env.empty model)
      (definition.equationFormula constructor) := by
  rw [FunctionDefinition.equationFormula]
  apply (forces_quantifyEquation
    (definition.fieldScope constructor)
    (definition.equationBody constructor) world).mpr
  intro future order values
  let fieldEnvironment := TreeEnv.ofValues
    (grammar := description.grammar)
    (definition.fieldScope constructor)
    (fun index =>
      (equationRealized.data.carrierEquiv
        (definition.fieldScope constructor)[index]).toFun (values index))
  let children : (index : Fin
      (description.grammar.fields constructor).length) ->
      Data.Tree description.grammar
        (description.grammar.fields constructor)[index] :=
    fun index => fieldEnvironment
      (description.grammar.fields constructor)[index]
      (Var.inPrefix (V := definition.plan.parameterSorts)
        (description.grammar.fields constructor) index)
  let parameters := TreeEnv.underPrefix
    (description.grammar.fields constructor) fieldEnvironment
  have reconstructed : TreeEnv.extendPrefix
      (description.grammar.fields constructor) children parameters =
        fieldEnvironment := by
    exact TreeEnv.extendPrefix_underPrefix
      (description.grammar.fields constructor) fieldEnvironment
  have bodyHolds := forces_equationBody definition equationRealized constructor
    children parameters future
  rw [reconstructed] at bodyHolds
  have modelEnvironment := TreeEnv.toModel_ofValues
    (description := description) equationRealized.data
    (definition.fieldScope constructor) values
  rw [modelEnvironment] at bodyHolds
  exact bodyHolds

end FunctionDefinition

namespace RecursiveInduction

variable {description : DataDescription S signature}
variable {definition : FunctionDefinition description}

/-- Soundness of generated induction when each constructor case has already
been justified in an arbitrary model realizing the generated trees. This is
the same finite-tree induction argument as `GeneratedDerives.soundness`, but
the case premises may use the recursive equation extension. -/
theorem sound {V : List S}
    {H : List (Form signature V)}
    (motive : forall sort : S, Form signature (sort :: V))
    (casesForces : forall (constructor : description.Constructor),
      forall (model : KripkeModel S signature),
        definition.EquationRealization model ->
        forall (world : model.frame.World) (environment : Env model V),
          Satisfies model world environment H ->
          Form.Forces model world environment
            (Form.inductionCase description motive constructor))
    (target : S) :
    forall (model : KripkeModel S signature),
      definition.EquationRealization model ->
      forall (world : model.frame.World) (environment : Env model V),
        Satisfies model world environment H ->
        Form.Forces model world environment
          (.all target (motive target)) := by
  intro model equationRealized world environment satisfied
  let realized := equationRealized.data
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
    intro sort constructor children induction environment satisfiedHere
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
              model.Carrier fields[index] :=
            fun index =>
              (realized.carrierEquiv fields[index]).invFun (children index)
          let fieldEnvironment := Env.extendPrefix fields arguments environment
          let hypotheses : List (Form signature (fields ++ V)) :=
            (List.finRange fields.length).map
              (fun index => Form.constructorHypothesis description motive
                entry index)
          let targetFormula : Form signature (fields ++ V) :=
            Form.instantiateUnder fields
              (Form.constructorTerm description entry)
              (motive (description.resultSort entry))
          have caseHolds := casesForces entry model equationRealized world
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
                          (motive (fields[index])))
                      rw [Form.forces_instantiateUnder fields
                        (.var (Var.inPrefix (V := V) fields index))
                        (motive (fields[index])) world fieldEnvironment]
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
                          ((realized.carrierEquiv (fields[index])).invFun
                            (children index)))
                        (motive (fields[index]))
                      exact induction index environment satisfiedHere)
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
                (realized.carrierEquiv (signature.functionArguments
                  (description.function entry))[index.val]).toFun
                    (arguments index)) = children := by
            funext index
            exact (realized.carrierEquiv (signature.functionArguments
              (description.function entry))[index]).right_inv
                (children index)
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

end RecursiveInduction

namespace RecursiveDerives

variable {description : DataDescription S signature}
variable {rank : signature.Function -> Nat}
variable {definition : FunctionDefinition description}
variable {checked : CheckedDefinition rank definition}

theorem soundness {mode : RMode} {V : List S}
    {H : List (Form signature V)} {formula : Form signature V}
    (proof : RecursiveDerives rank definition checked mode H formula) :
    forall (model : KripkeModel S signature),
      definition.EquationRealization model ->
      forall (world : model.frame.World) (environment : Env model V),
        Satisfies model world environment H ->
        Form.Forces model world environment formula := by
  induction proof with
  | core generated =>
      intro model realized world environment satisfied
      exact GeneratedDerives.soundness description generated model
        realized.data world environment satisfied
  | equation constructor =>
      intro model realized world environment satisfied
      let formula := definition.equationFormula constructor
      have closed := FunctionDefinition.equationFormula_forces
        definition realized constructor world
      have pullled : Form.Forces model world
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
      have renamed := (Form.forces_rename
        (fun sort entry => False.elim (Var.empty sort entry))
        world environment formula).mpr pullled
      exact renamed
  | equationInstance constructor fieldTerms parameterTerms =>
      intro model realized world environment satisfied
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
  | allIntro sort body premise proofIH =>
      intro model realized world environment satisfied future order value
      exact proofIH model realized future (Env.extend environment value)
        (Satisfies.weaken_rename order satisfied)
  | impIntro premise proofIH =>
      intro model realized world environment satisfied future order
        antecedentHolds
      exact proofIH model realized future environment (by
        intro formula member
        cases member with
        | head _ => exact antecedentHolds
        | tail _ older =>
            exact Form.forces_mono formula world future environment order
              (satisfied formula older))
  | impElim function argument functionIH argumentIH =>
      intro model realized world environment satisfied
      exact functionIH model realized world environment satisfied world
        (model.frame.refl world)
        (argumentIH model realized world environment satisfied)
  | allElim body term premise proofIH =>
      intro model realized world environment satisfied
      rw [Form.forces_open]
      exact proofIH model realized world environment satisfied world
        (model.frame.refl world) (Term.eval environment term)
  | eqReplace equality slot premise equalityIH proofIH =>
      intro model realized world environment satisfied
      have equalityValues := equalityIH model realized world environment satisfied
      have slotHolds : Form.Forces model world
          (Env.extend environment (Term.eval environment _)) slot :=
        (Form.forces_open _ world environment slot).mp
          (proofIH model realized world environment satisfied)
      rw [equalityValues] at slotHolds
      exact (Form.forces_open _ world environment slot).mpr slotHolds
  | induct motive cases target casesIH =>
      intro model realized world environment satisfied
      exact RecursiveInduction.sound (description := description)
        (motive := motive)
        (fun constructor => casesIH constructor)
        target model realized world environment satisfied

end RecursiveDerives

end Logic.Reasoning
