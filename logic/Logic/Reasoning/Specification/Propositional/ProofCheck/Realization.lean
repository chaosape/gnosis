import Logic.Reasoning.Specification.Propositional.ProofCheck.Model
import Logic.Reasoning.Declarations.RecursionSoundness

namespace Logic.Reasoning.Specification.Propositional.ProofCheck
open Logic.Reasoning

private theorem occurs_argument (symbol head : Fn)
    {V : List SortCode}
    (arguments : (index : Fin (signature.functionArguments head).length) ->
      Term signature V (signature.functionArguments head)[index])
    (index : Fin (signature.functionArguments head).length)
    (occurs : FunctionDefinition.TermOccurs symbol (arguments index)) :
    FunctionDefinition.TermOccurs symbol
      (Term.apply (signature := signature) head arguments) := by
  unfold FunctionDefinition.TermOccurs
  rw [FunctionDefinition.Term.symbols]
  exact List.mem_cons_of_mem _
    (List.mem_flatMap.mpr (Exists.intro index (And.intro (List.mem_finRange index) occurs)))

private theorem occurs_head {V : List SortCode} (symbol : Fn)
    (arguments : (index : Fin (signature.functionArguments symbol).length) ->
      Term signature V (signature.functionArguments symbol)[index]) :
    FunctionDefinition.TermOccurs symbol
      (Term.apply (signature := signature) symbol arguments) := by
  unfold FunctionDefinition.TermOccurs
  rw [FunctionDefinition.Term.symbols]
  exact List.mem_cons_self

private theorem evaluateStrict_helpers_congr
    {definition : FunctionDefinition description}
    {rank : Fn -> Nat}
    {constructor : description.ConstructorAt definition.recursiveSort}
    {sort : SortCode}
    {term : Term signature (definition.fieldScope constructor) sort}
    (strict : definition.StrictBody term)
    (bound : forall symbol,
      FunctionDefinition.TermOccurs symbol term ->
      (symbol = definition.function -> False) ->
      rank symbol < rank definition.function)
    (helpersA helpersB : definition.Helpers)
    (agree : forall (symbol : Fn)
      (different : (symbol = definition.function) -> False),
      rank symbol < rank definition.function ->
      forall (arguments : (index : Fin
        (signature.functionArguments symbol).length) ->
          Tree (signature.functionArguments symbol)[index]),
      helpersA.interpret symbol different arguments =
        helpersB.interpret symbol different arguments)
    (recursiveA recursiveB : FunctionDefinition.RecursiveCall definition constructor)
    (recursiveAgree : forall parameters index sameSort,
      recursiveA parameters index sameSort = recursiveB parameters index sameSort)
    (environment : TreeEnv description.grammar
      (definition.fieldScope constructor)) :
    FunctionDefinition.evaluateStrict definition helpersA strict
        recursiveA environment =
      FunctionDefinition.evaluateStrict definition helpersB strict
        recursiveB environment := by
  induction strict with
  | var entry => rfl
  | other different arguments strictArguments induction =>
      rename_i symbol
      rw [FunctionDefinition.evaluateStrict_other,
        FunctionDefinition.evaluateStrict_other]
      have decrease := bound symbol
        (occurs_head symbol arguments) different
      rw [agree symbol different decrease]
      apply congrArg (helpersB.interpret symbol different)
      funext index
      exact induction index (fun inner occ innerDifferent =>
        bound inner (occurs_argument inner symbol arguments index occ) innerDifferent)
  | self arguments strictArguments recursiveChild induction =>
      rw [FunctionDefinition.evaluateStrict_self,
        FunctionDefinition.evaluateStrict_self]
      have environmentAgree :
          TreeEnv.ofValues (grammar := description.grammar)
              definition.plan.parameterSorts
                (fun index =>
                  let argument := definition.plan.parameterArgument index
                  let value := FunctionDefinition.evaluateStrict definition helpersA
                    (strictArguments argument) recursiveA environment
                  cast (congrArg (Data.Tree description.grammar)
                    (definition.plan.role_sorted argument index
                      (definition.plan.role_parameter index))) value) =
            TreeEnv.ofValues (grammar := description.grammar)
              definition.plan.parameterSorts
                (fun index =>
                  let argument := definition.plan.parameterArgument index
                  let value := FunctionDefinition.evaluateStrict definition helpersB
                    (strictArguments argument) recursiveB environment
                  cast (congrArg (Data.Tree description.grammar)
                    (definition.plan.role_sorted argument index
                      (definition.plan.role_parameter index))) value) := by
        apply TreeEnv.ofValues_congr
        intro index
        dsimp only
        rw [induction (definition.plan.parameterArgument index)
          (fun inner occ innerDifferent =>
            bound inner
              (occurs_argument inner definition.function arguments
                (definition.plan.parameterArgument index) occ) innerDifferent)]
      rw [environmentAgree]
      exact recursiveAgree _ recursiveChild.index recursiveChild.sameSort

private theorem runWith_helpers_congr
    {definition : FunctionDefinition description}
    {rank : Fn -> Nat}
    (checked : CheckedDefinition rank definition)
    (helpersA helpersB : definition.Helpers)
    (agree : forall (symbol : Fn)
      (different : (symbol = definition.function) -> False),
      rank symbol < rank definition.function ->
      forall (arguments : (index : Fin
        (signature.functionArguments symbol).length) ->
          Tree (signature.functionArguments symbol)[index]),
      helpersA.interpret symbol different arguments =
        helpersB.interpret symbol different arguments) :
    forall {sort : SortCode} (tree : Tree sort)
      (same : sort = definition.recursiveSort)
      (parameters : TreeEnv description.grammar definition.plan.parameterSorts),
      definition.runWith checked.strict helpersA tree same parameters =
        definition.runWith checked.strict helpersB tree same parameters := by
  intro sort tree same parameters
  revert same parameters
  induction tree using Data.Tree.rec with
  | node constructor children induction =>
      intro same parameters
      cases same
      change definition.evaluateStrict helpersA
          (checked.strict.strict constructor)
          (fun newParameters index childSort =>
            definition.runWith checked.strict helpersA (children index)
              childSort newParameters)
          (TreeEnv.extendPrefix (constructorFields constructor.val) children parameters) =
        definition.evaluateStrict helpersB
          (checked.strict.strict constructor)
          (fun newParameters index childSort =>
            definition.runWith checked.strict helpersB (children index)
              childSort newParameters)
          (TreeEnv.extendPrefix (constructorFields constructor.val) children parameters)
      apply evaluateStrict_helpers_congr
        (checked.strict.strict constructor)
        (fun symbol occurs different =>
          FunctionDefinition.HelperOrdered.decrease_of_occurs
            (rank := rank) (bound := definition.function) (symbol := symbol)
            (checked.ordered constructor) occurs different)
        helpersA helpersB agree
      next =>
        intro newParameters index childSort
        exact induction index childSort newParameters

private theorem run_helpers_congr
    {definition : FunctionDefinition description}
    {rank : Fn -> Nat}
    (checked : CheckedDefinition rank definition)
    (helpersA helpersB : definition.Helpers)
    (agree : forall (symbol : Fn)
      (different : (symbol = definition.function) -> False),
      rank symbol < rank definition.function ->
      forall (arguments : (index : Fin
        (signature.functionArguments symbol).length) ->
          Tree (signature.functionArguments symbol)[index]),
      helpersA.interpret symbol different arguments =
        helpersB.interpret symbol different arguments)
    (parameters : TreeEnv description.grammar definition.plan.parameterSorts)
    (tree : Tree definition.recursiveSort) :
    definition.run checked.strict helpersA parameters tree =
      definition.run checked.strict helpersB parameters tree :=
  runWith_helpers_congr checked helpersA helpersB agree tree rfl parameters

private theorem checkerInterpret_step (fuel : Nat) (operation : Operation)
    (arguments : (index : Fin
      (signature.functionArguments (Fn.op operation)).length) ->
        Tree (signature.functionArguments (Fn.op operation))[index])
    (bound : definitionRank (Fn.op operation) <= fuel + 1)
    (ih : forall (symbol : Fn)
      (arguments : (index : Fin
        (signature.functionArguments symbol).length) ->
          Tree (signature.functionArguments symbol)[index]),
      definitionRank symbol <= fuel ->
      checkerInterpret fuel symbol arguments =
        checkerInterpret (fuel + 1) symbol arguments) :
    checkerInterpret (fuel + 1) (Fn.op operation) arguments =
      checkerInterpret (fuel + 2) (Fn.op operation) arguments := by
  cases hEntry : operationEntry operation with
  | none =>
      cases operation <;> simp [operationEntry] at hEntry
  | some entry =>
      rw [checkerInterpret.eq_2, checkerInterpret.eq_2]
      rw [checkerInterpretStep.eq_2 (checkerInterpret fuel) operation
        arguments]
      rw [checkerInterpretStep.eq_2 (checkerInterpret (fuel + 1)) operation
        arguments]
      dsimp only
      rw [hEntry]
      dsimp only
      apply congrArg (fun result =>
        cast (congrArg (fun symbol => Tree (signature.functionResult symbol))
          entry.same) result)
      apply run_helpers_congr entry.checked
      intro helper nameDifferent decreased helperArguments
      apply ih helper helperArguments
      have decreased' : definitionRank helper <
          definitionRank (Fn.op operation) := by
        simpa [entry.same] using decreased
      omega


private theorem checkerInterpret_stable_aux :
    forall (fuel : Nat) (symbol : Fn)
      (arguments : (index : Fin
        (signature.functionArguments symbol).length) ->
          Tree (signature.functionArguments symbol)[index]),
      definitionRank symbol <= fuel ->
      checkerInterpret fuel symbol arguments =
        checkerInterpret (fuel + 1) symbol arguments := by
  intro fuel
  induction fuel with
  | zero =>
      intro symbol arguments bound
      cases symbol with
      | ctor constructor => rfl
      | op operation =>
          cases operation <;> simp [definitionRank] at bound
  | succ fuel ih =>
      intro symbol arguments bound
      cases symbol with
      | ctor constructor => rfl
      | op operation =>
          exact checkerInterpret_step fuel _ arguments bound ih

private theorem alignArguments_roundtrip {left right : Fn} (same : left = right)
    (arguments : (index : Fin (signature.functionArguments left).length) ->
      Tree (signature.functionArguments left)[index]) :
    alignArguments same.symm (alignArguments same arguments) = arguments := by
  cases same
  rfl

private theorem checkerInterpret_align (fuel : Nat) {left right : Fn}
    (same : left = right)
    (arguments : (index : Fin (signature.functionArguments left).length) ->
      Tree (signature.functionArguments left)[index]) :
    checkerInterpret fuel left arguments =
      cast (congrArg Tree (congrArg signature.functionResult same.symm))
        (checkerInterpret fuel right (alignArguments same arguments)) := by
  cases same
  rfl

private theorem treeEnv_eq_ofValues
    {scope : List SortCode} (environment : TreeEnv description.grammar scope) :
    environment = TreeEnv.ofValues (grammar := description.grammar) scope
      (fun index => environment scope[index]
        (Var.indexed scope index)) := by
  induction scope with
  | nil =>
      funext sort entry
      nomatch entry
  | cons first rest induction =>
      funext sort entry
      cases entry with
      | head _ => rfl
      | tail _ older =>
          exact congrFun (congrFun (induction
            (fun sort entry => environment sort (.tail first entry)))
            sort) older

private theorem parameterEnvironment_eq
    (definition : FunctionDefinition description)
    (arguments : (index : Fin
      (signature.functionArguments definition.function).length) ->
        Tree (signature.functionArguments definition.function)[index])
    (parameters : TreeEnv description.grammar definition.plan.parameterSorts)
    (agrees : forall (parameter : Fin definition.plan.parameterSorts.length),
      cast (congrArg Tree
        (definition.plan.role_sorted
          (definition.plan.parameterArgument parameter) parameter
          (definition.plan.role_parameter parameter)))
        (arguments (definition.plan.parameterArgument parameter)) =
      parameters definition.plan.parameterSorts[parameter]
        (Var.indexed definition.plan.parameterSorts parameter)) :
    parameterEnvironment definition arguments = parameters := by
  rw [treeEnv_eq_ofValues parameters]
  apply TreeEnv.ofValues_congr
  intro parameter
  exact agrees parameter

def checkerEntryRealization (operation : Operation)
    (entry : OperationEntry operation)
    (entryEquation : operationEntry operation = some entry)
    (bound : definitionRank (Fn.op operation) <= 6) :
    entry.definition.EquationRealization checkerModel where
  checked := entry.checked.strict
  data := checkerData
  call_agrees := by
    intro arguments recursiveTree parameters recursiveAgree parameterAgree
    let treeArguments : (index : Fin
        (signature.functionArguments entry.definition.function).length) ->
          Tree (signature.functionArguments entry.definition.function)[index] :=
      arguments
    let operationArguments := alignArguments entry.same treeArguments
    have aligned : alignArguments entry.same.symm operationArguments = treeArguments :=
      alignArguments_roundtrip entry.same treeArguments
    change checkerInterpret 6 entry.definition.function treeArguments =
      entry.definition.run entry.checked.strict
        (entry.definition.modelHelpers checkerData) parameters recursiveTree
    rw [checkerInterpret_align 6 entry.same treeArguments]
    rw [checkerInterpret.eq_2]
    rw [checkerInterpretStep.eq_2 (checkerInterpret 5) operation operationArguments
      ]
    dsimp only
    rw [entryEquation]
    dsimp only
    rw [aligned]
    have parametersEq := parameterEnvironment_eq entry.definition treeArguments
      parameters (by
        intro parameter
        simpa [checkerData, checkerModel] using parameterAgree parameter)
    have recursiveEq :
        ProofCheck.recursiveTree entry.definition treeArguments = recursiveTree := by
      simpa [ProofCheck.recursiveTree, checkerData, checkerModel] using recursiveAgree
    rw [parametersEq, recursiveEq]
    rw [FunctionDefinition.cast_symm_cast
      (A := fun symbol => Tree (signature.functionResult symbol))
      entry.same.symm]
    apply run_helpers_congr entry.checked
      (helpersA := { interpret := fun symbol _ arguments =>
          checkerInterpret 5 symbol arguments })
      (helpersB := entry.definition.modelHelpers checkerData)
    intro helper helperDifferent decreased helperArguments
    change checkerInterpret 5 helper helperArguments =
      checkerInterpret 6 helper helperArguments
    rw [checkerInterpret_stable_aux 5 helper helperArguments]
    next =>
      have decreased' : definitionRank helper < definitionRank (Fn.op operation) := by
        simpa [entry.same] using decreased
      omega

end Logic.Reasoning.Specification.Propositional.ProofCheck
