import Logic.Reasoning.Specification.Propositional.ProofCheck.Definitions
import Logic.Reasoning.GeneratedSoundness

/-! Concrete generated-tree model for the T04 checker.  The conversion to
ordinary Lean data is only a model interpretation.  The R definitions and
their joint realization are independent of this executable comparison. -/

namespace Logic.Reasoning.Specification.Propositional.ProofCheck

open Logic.Reasoning

inductive ModeData where
  | full | free
  deriving DecidableEq, Repr

inductive FormulaData where
  | atom (label : Nat)
  | one
  | tensor (left right : FormulaData)
  | lolli (domain codomain : FormulaData)
  | conj (left right : FormulaData)
  | plus (left right : FormulaData)
  | top
  | zero
  | bang (body : FormulaData)
  deriving DecidableEq, Repr

inductive WitnessData where
  | empty
  | keep (head : FormulaData) (tail : WitnessData)
  | swap (first second : FormulaData) (tail : WitnessData)
  | trans (middle : List FormulaData) (left right : WitnessData)
  deriving DecidableEq, Repr

inductive ProofData where
  | identity (mode : ModeData) (context : List FormulaData) (formula : FormulaData)
  | exchange (mode : ModeData) (context : List FormulaData) (formula : FormulaData)
      (child : ProofData) (witness : WitnessData)
  | tensorRight (mode : ModeData) (context : List FormulaData) (formula : FormulaData)
      (left right : ProofData)
  | malformed (mode : ModeData) (context : List FormulaData) (formula : FormulaData)
  deriving DecidableEq, Repr

abbrev Semantic : SortCode -> Type
  | .mode => ModeData
  | .formula => FormulaData
  | .context => List FormulaData
  | .label => Nat
  | .verdict => Bool
  | .witness => WitnessData
  | .proof => ProofData

abbrev Tree (sort : SortCode) := Data.Tree description.grammar sort

def value : {sort : SortCode} -> Tree sort -> Semantic sort
  | .mode, .node constructor _ =>
      match constructor with
      | { val := .modeFull, property := _ } => ModeData.full
      | { val := .modeFree, property := _ } => ModeData.free
  | .label, .node constructor children =>
      match constructor with
      | { val := .labelZero, property := _ } => 0
      | { val := .labelSucc, property := _ } =>
          Nat.succ (value (children (Fin.mk 0 (by simp [constructorFields]))))
  | .verdict, .node constructor _ =>
      match constructor with
      | { val := .verdictFalse, property := _ } => false
      | { val := .verdictTrue, property := _ } => true
  | .formula, .node constructor children =>
      match constructor with
      | { val := .formulaAtom, property := _ } =>
          FormulaData.atom (value (children (Fin.mk 0 (by simp [constructorFields]))))
      | { val := .formulaOne, property := _ } => .one
      | { val := .formulaTensor, property := _ } =>
          .tensor (value (children (Fin.mk 0 (by simp [constructorFields]))))
            (value (children (Fin.mk 1 (by simp [constructorFields]))))
      | { val := .formulaLolli, property := _ } =>
          .lolli (value (children (Fin.mk 0 (by simp [constructorFields]))))
            (value (children (Fin.mk 1 (by simp [constructorFields]))))
      | { val := .formulaConj, property := _ } =>
          .conj (value (children (Fin.mk 0 (by simp [constructorFields]))))
            (value (children (Fin.mk 1 (by simp [constructorFields]))))
      | { val := .formulaPlus, property := _ } =>
          .plus (value (children (Fin.mk 0 (by simp [constructorFields]))))
            (value (children (Fin.mk 1 (by simp [constructorFields]))))
      | { val := .formulaTop, property := _ } => .top
      | { val := .formulaZero, property := _ } => .zero
      | { val := .formulaBang, property := _ } =>
          .bang (value (children (Fin.mk 0 (by simp [constructorFields]))))
  | .context, .node constructor children =>
      match constructor with
      | { val := .contextNil, property := _ } => []
      | { val := .contextCons, property := _ } =>
          value (children (Fin.mk 0 (by simp [constructorFields]))) ::
            value (children (Fin.mk 1 (by simp [constructorFields])))
  | .witness, .node constructor children =>
      match constructor with
      | { val := .witnessEmpty, property := _ } => .empty
      | { val := .witnessKeep, property := _ } =>
          .keep (value (children (Fin.mk 0 (by simp [constructorFields]))))
            (value (children (Fin.mk 1 (by simp [constructorFields]))))
      | { val := .witnessSwap, property := _ } =>
          .swap (value (children (Fin.mk 0 (by simp [constructorFields]))))
            (value (children (Fin.mk 1 (by simp [constructorFields]))))
            (value (children (Fin.mk 2 (by simp [constructorFields]))))
      | { val := .witnessTrans, property := _ } =>
          .trans (value (children (Fin.mk 0 (by simp [constructorFields]))))
            (value (children (Fin.mk 1 (by simp [constructorFields]))))
            (value (children (Fin.mk 2 (by simp [constructorFields]))))
  | .proof, .node constructor children =>
      match constructor with
      | { val := .proofIdentity, property := _ } =>
          .identity (value (children (Fin.mk 0 (by simp [constructorFields]))))
            (value (children (Fin.mk 1 (by simp [constructorFields]))))
            (value (children (Fin.mk 2 (by simp [constructorFields]))))
      | { val := .proofExchange, property := _ } =>
          .exchange (value (children (Fin.mk 0 (by simp [constructorFields]))))
            (value (children (Fin.mk 1 (by simp [constructorFields]))))
            (value (children (Fin.mk 2 (by simp [constructorFields]))))
            (value (children (Fin.mk 3 (by simp [constructorFields]))))
            (value (children (Fin.mk 4 (by simp [constructorFields]))))
      | { val := .proofTensorRight, property := _ } =>
          .tensorRight (value (children (Fin.mk 0 (by simp [constructorFields]))))
            (value (children (Fin.mk 1 (by simp [constructorFields]))))
            (value (children (Fin.mk 2 (by simp [constructorFields]))))
            (value (children (Fin.mk 3 (by simp [constructorFields]))))
            (value (children (Fin.mk 4 (by simp [constructorFields]))))
      | { val := .proofMalformed, property := _ } =>
          .malformed (value (children (Fin.mk 0 (by simp [constructorFields]))))
            (value (children (Fin.mk 1 (by simp [constructorFields]))))
            (value (children (Fin.mk 2 (by simp [constructorFields]))))

abbrev labelValue (tree : Tree .label) : Nat := value tree
abbrev verdictValue (tree : Tree .verdict) : Bool := value tree
abbrev modeValue (tree : Tree .mode) : ModeData := value tree
abbrev formulaValue (tree : Tree .formula) : FormulaData := value tree
abbrev contextValue (tree : Tree .context) : List FormulaData := value tree
abbrev witnessValue (tree : Tree .witness) : WitnessData := value tree
abbrev proofValue (tree : Tree .proof) : ProofData := value tree

def quoteMode : ModeData -> Tree .mode
  | .full => .node ({ val := .modeFull, property := rfl } : description.ConstructorAt .mode)
      (fun index => nomatch index)
  | .free => .node ({ val := .modeFree, property := rfl } : description.ConstructorAt .mode)
      (fun index => nomatch index)

def quoteLabel : Nat -> Tree .label
  | 0 => .node ({ val := .labelZero, property := rfl } : description.ConstructorAt .label)
      (fun index => nomatch index)
  | n + 1 => .node ({ val := .labelSucc, property := rfl } : description.ConstructorAt .label)
      (at1 (quoteLabel n))

def quoteVerdict : Bool -> Tree .verdict
  | false => .node ({ val := .verdictFalse, property := rfl } : description.ConstructorAt .verdict)
      (fun index => nomatch index)
  | true => .node ({ val := .verdictTrue, property := rfl } : description.ConstructorAt .verdict)
      (fun index => nomatch index)

mutual
  def quoteFormula : FormulaData -> Tree .formula
    | .atom label => .node
        ({ val := .formulaAtom, property := rfl } : description.ConstructorAt .formula)
        (at1 (quoteLabel label))
    | .one => .node
        ({ val := .formulaOne, property := rfl } : description.ConstructorAt .formula)
        (fun index => nomatch index)
    | .tensor left right => .node
        ({ val := .formulaTensor, property := rfl } : description.ConstructorAt .formula)
        (at2 (quoteFormula left) (quoteFormula right))
    | .lolli domain codomain => .node
        ({ val := .formulaLolli, property := rfl } : description.ConstructorAt .formula)
        (at2 (quoteFormula domain) (quoteFormula codomain))
    | .conj left right => .node
        ({ val := .formulaConj, property := rfl } : description.ConstructorAt .formula)
        (at2 (quoteFormula left) (quoteFormula right))
    | .plus left right => .node
        ({ val := .formulaPlus, property := rfl } : description.ConstructorAt .formula)
        (at2 (quoteFormula left) (quoteFormula right))
    | .top => .node
        ({ val := .formulaTop, property := rfl } : description.ConstructorAt .formula)
        (fun index => nomatch index)
    | .zero => .node
        ({ val := .formulaZero, property := rfl } : description.ConstructorAt .formula)
        (fun index => nomatch index)
    | .bang body => .node
        ({ val := .formulaBang, property := rfl } : description.ConstructorAt .formula)
        (at1 (quoteFormula body))

  def quoteContext : List FormulaData -> Tree .context
    | [] => .node
        ({ val := .contextNil, property := rfl } : description.ConstructorAt .context)
        (fun index => nomatch index)
    | head :: tail => .node
        ({ val := .contextCons, property := rfl } : description.ConstructorAt .context)
        (at2 (quoteFormula head) (quoteContext tail))

  def quoteWitness : WitnessData -> Tree .witness
    | .empty => .node
        ({ val := .witnessEmpty, property := rfl } : description.ConstructorAt .witness)
        (fun index => nomatch index)
    | .keep head tail => .node
        ({ val := .witnessKeep, property := rfl } : description.ConstructorAt .witness)
        (at2 (quoteFormula head) (quoteWitness tail))
    | .swap first second tail => .node
        ({ val := .witnessSwap, property := rfl } : description.ConstructorAt .witness)
        (at3 (quoteFormula first) (quoteFormula second) (quoteWitness tail))
    | .trans middle left right => .node
        ({ val := .witnessTrans, property := rfl } : description.ConstructorAt .witness)
        (at3 (quoteContext middle) (quoteWitness left) (quoteWitness right))

  def quoteProof : ProofData -> Tree .proof
    | .identity mode context formula => .node
        ({ val := .proofIdentity, property := rfl } : description.ConstructorAt .proof)
        (at3 (quoteMode mode) (quoteContext context) (quoteFormula formula))
    | .exchange mode context formula child witness => .node
        ({ val := .proofExchange, property := rfl } : description.ConstructorAt .proof)
        (at5 (quoteMode mode) (quoteContext context) (quoteFormula formula)
          (quoteProof child) (quoteWitness witness))
    | .tensorRight mode context formula left right => .node
        ({ val := .proofTensorRight, property := rfl } : description.ConstructorAt .proof)
        (at5 (quoteMode mode) (quoteContext context) (quoteFormula formula)
          (quoteProof left) (quoteProof right))
    | .malformed mode context formula => .node
        ({ val := .proofMalformed, property := rfl } : description.ConstructorAt .proof)
        (at3 (quoteMode mode) (quoteContext context) (quoteFormula formula))
end

def formulaTagValue : FormulaData -> Nat
  | .atom _ => 0
  | .one => 1
  | .tensor _ _ => 2
  | .lolli _ _ => 3
  | .conj _ _ => 4
  | .plus _ _ => 5
  | .top => 6
  | .zero => 7
  | .bang _ => 8

def formulaDataValue : FormulaData -> Nat
  | .atom label => label
  | _ => 0

def formulaLeftValue : FormulaData -> FormulaData
  | .tensor left _ => left
  | .lolli left _ => left
  | .conj left _ => left
  | .plus left _ => left
  | _ => .zero

def formulaRightValue : FormulaData -> FormulaData
  | .tensor _ right => right
  | .lolli _ right => right
  | .conj _ right => right
  | .plus _ right => right
  | _ => .zero

def formulaBodyValue : FormulaData -> FormulaData
  | .bang body => body
  | _ => .zero

def witnessSourceValue : WitnessData -> List FormulaData
  | .empty => []
  | .keep head tail => head :: witnessSourceValue tail
  | .swap first second tail => first :: second :: witnessSourceValue tail
  | .trans _ left _ => witnessSourceValue left

def witnessTargetValue : WitnessData -> List FormulaData
  | .empty => []
  | .keep head tail => head :: witnessTargetValue tail
  | .swap first second tail => second :: first :: witnessTargetValue tail
  | .trans _ _ right => witnessTargetValue right

def witnessCheckValue : WitnessData -> Bool
  | .empty => true
  | .keep _ tail => witnessCheckValue tail
  | .swap _ _ tail => witnessCheckValue tail
  | .trans middle left right =>
      witnessCheckValue left && witnessCheckValue right &&
        decide (witnessTargetValue left = middle) &&
        decide (witnessSourceValue right = middle)

def proofModeValue : ProofData -> ModeData
  | .identity mode _ _ => mode
  | .exchange mode _ _ _ _ => mode
  | .tensorRight mode _ _ _ _ => mode
  | .malformed mode _ _ => mode

def proofContextValue : ProofData -> List FormulaData
  | .identity _ context _ => context
  | .exchange _ context _ _ _ => context
  | .tensorRight _ context _ _ _ => context
  | .malformed _ context _ => context

def proofFormulaValue : ProofData -> FormulaData
  | .identity _ _ formula => formula
  | .exchange _ _ formula _ _ => formula
  | .tensorRight _ _ formula _ _ => formula
  | .malformed _ _ formula => formula

def proofCheckValue : ProofData -> Bool
  | .identity _ context formula => decide (context = [formula])
  | .exchange mode context formula child witness =>
      proofCheckValue child && decide (mode = proofModeValue child) &&
        decide (formula = proofFormulaValue child) && witnessCheckValue witness &&
        decide (proofContextValue child = witnessSourceValue witness) &&
        decide (context = witnessTargetValue witness)
  | .tensorRight mode context formula left right =>
      proofCheckValue left && proofCheckValue right &&
        decide (mode = proofModeValue left) && decide (mode = proofModeValue right) &&
        decide (formula = FormulaData.tensor (proofFormulaValue left)
          (proofFormulaValue right)) &&
        decide (context = proofContextValue left ++ proofContextValue right)
  | .malformed _ _ _ => false

def proofHeightValue : ProofData -> Nat
  | .identity _ _ _ => 1
  | .exchange _ _ _ child _ => proofHeightValue child + 1
  | .tensorRight _ _ _ left right =>
      Nat.max (proofHeightValue left) (proofHeightValue right) + 1
  | .malformed _ _ _ => 1

def modeTagValue : ModeData -> Nat
  | .full => 0
  | .free => 1

def contextTagValue : List FormulaData -> Nat
  | [] => 0
  | _ :: _ => 1

def interpret (symbol : Fn)
    (arguments : (index : Fin
      (signature.functionArguments symbol).length) ->
        Tree ((signature.functionArguments symbol)[index])) :
    Tree (signature.functionResult symbol) :=
  match symbol with
  | .ctor constructor =>
      Data.Tree.node
        ({ val := constructor, property := rfl } : description.ConstructorAt _)
        arguments
  | .op .verdictNot =>
      quoteVerdict (!verdictValue (arguments (Fin.mk 0 (by decide))))
  | .op .verdictAnd =>
      quoteVerdict (verdictValue (arguments (Fin.mk 0 (by decide))) &&
        verdictValue (arguments (Fin.mk 1 (by decide))))
  | .op .labelIsZero =>
      quoteVerdict (labelValue (arguments (Fin.mk 0 (by decide))) == 0)
  | .op .labelPred =>
      quoteLabel (Nat.pred (labelValue (arguments (Fin.mk 0 (by decide)))))
  | .op .labelEqual =>
      quoteVerdict (labelValue (arguments (Fin.mk 0 (by decide))) ==
        labelValue (arguments (Fin.mk 1 (by decide))))
  | .op .labelAdd =>
      quoteLabel (labelValue (arguments (Fin.mk 0 (by decide))) +
        labelValue (arguments (Fin.mk 1 (by decide))))
  | .op .labelMax =>
      quoteLabel (Nat.max (labelValue (arguments (Fin.mk 0 (by decide))))
        (labelValue (arguments (Fin.mk 1 (by decide)))))
  | .op .modeTag =>
      quoteLabel (modeTagValue (modeValue (arguments (Fin.mk 0 (by decide)))))
  | .op .modeEqual =>
      quoteVerdict (modeValue (arguments (Fin.mk 0 (by decide))) ==
        modeValue (arguments (Fin.mk 1 (by decide))))
  | .op .formulaTag =>
      quoteLabel (formulaTagValue (formulaValue (arguments (Fin.mk 0 (by decide)))))
  | .op .formulaData =>
      quoteLabel (formulaDataValue (formulaValue (arguments (Fin.mk 0 (by decide)))))
  | .op .formulaLeft =>
      quoteFormula (formulaLeftValue (formulaValue (arguments (Fin.mk 0 (by decide)))))
  | .op .formulaRight =>
      quoteFormula (formulaRightValue (formulaValue (arguments (Fin.mk 0 (by decide)))))
  | .op .formulaBody =>
      quoteFormula (formulaBodyValue (formulaValue (arguments (Fin.mk 0 (by decide)))))
  | .op .formulaEqual =>
      quoteVerdict (formulaValue (arguments (Fin.mk 0 (by decide))) ==
        formulaValue (arguments (Fin.mk 1 (by decide))))
  | .op .contextTag =>
      quoteLabel (contextTagValue (contextValue (arguments (Fin.mk 0 (by decide)))))
  | .op .contextHead =>
      quoteFormula (match contextValue (arguments (Fin.mk 0 (by decide))) with
        | head :: _ => head
        | [] => .zero)
  | .op .contextTail =>
      quoteContext (match contextValue (arguments (Fin.mk 0 (by decide))) with
        | _ :: tail => tail
        | [] => [])
  | .op .contextEqual =>
      quoteVerdict (contextValue (arguments (Fin.mk 0 (by decide))) ==
        contextValue (arguments (Fin.mk 1 (by decide))))
  | .op .contextAppend =>
      quoteContext (contextValue (arguments (Fin.mk 0 (by decide))) ++
        contextValue (arguments (Fin.mk 1 (by decide))))
  | .op .witnessSource =>
      quoteContext (witnessSourceValue
        (witnessValue (arguments (Fin.mk 0 (by decide)))))
  | .op .witnessTarget =>
      quoteContext (witnessTargetValue
        (witnessValue (arguments (Fin.mk 0 (by decide)))))
  | .op .witnessCheck =>
      quoteVerdict (witnessCheckValue
        (witnessValue (arguments (Fin.mk 0 (by decide)))))
  | .op .proofMode =>
      quoteMode (proofModeValue (proofValue (arguments (Fin.mk 0 (by decide)))))
  | .op .proofContext =>
      quoteContext (proofContextValue
        (proofValue (arguments (Fin.mk 0 (by decide)))))
  | .op .proofFormula =>
      quoteFormula (proofFormulaValue
        (proofValue (arguments (Fin.mk 0 (by decide)))))
  | .op .proofCheck =>
      quoteVerdict (proofCheckValue
        (proofValue (arguments (Fin.mk 0 (by decide)))))
  | .op .proofHeight =>
      quoteLabel (proofHeightValue
        (proofValue (arguments (Fin.mk 0 (by decide)))))

def emptyTree : (sort : SortCode) -> Tree sort
  | .mode => quoteMode .full
  | .formula => quoteFormula .one
  | .context => quoteContext []
  | .label => quoteLabel 0
  | .verdict => quoteVerdict false
  | .witness => quoteWitness .empty
  | .proof => quoteProof (.malformed .full [] .one)

structure OperationEntry (operation : Operation) where
  definition : FunctionDefinition description
  same : definition.function = Fn.op operation
  checked : CheckedDefinition definitionRank definition

def operationEntry : (operation : Operation) -> Option (OperationEntry operation)
  | .verdictNot => some (OperationEntry.mk verdictNotDefinition rfl verdictNotChecked)
  | .verdictAnd => some (OperationEntry.mk verdictAndDefinition rfl verdictAndChecked)
  | .labelIsZero => some (OperationEntry.mk labelIsZeroDefinition rfl labelIsZeroChecked)
  | .labelPred => some (OperationEntry.mk labelPredDefinition rfl labelPredChecked)
  | .labelEqual => some (OperationEntry.mk labelEqualDefinition rfl labelEqualChecked)
  | .labelAdd => some (OperationEntry.mk labelAddDefinition rfl labelAddChecked)
  | .labelMax => some (OperationEntry.mk labelMaxDefinition rfl labelMaxChecked)
  | .modeTag => some (OperationEntry.mk modeTagDefinition rfl modeTagChecked)
  | .modeEqual => some (OperationEntry.mk modeEqualDefinition rfl modeEqualChecked)
  | .formulaTag => some (OperationEntry.mk formulaTagDefinition rfl formulaTagChecked)
  | .formulaData => some (OperationEntry.mk formulaDataDefinition rfl formulaDataChecked)
  | .formulaLeft => some (OperationEntry.mk formulaLeftDefinition rfl formulaLeftChecked)
  | .formulaRight => some (OperationEntry.mk formulaRightDefinition rfl formulaRightChecked)
  | .formulaBody => some (OperationEntry.mk formulaBodyDefinition rfl formulaBodyChecked)
  | .formulaEqual => some (OperationEntry.mk formulaEqualDefinition rfl formulaEqualChecked)
  | .contextTag => some (OperationEntry.mk contextTagDefinition rfl contextTagChecked)
  | .contextHead => some (OperationEntry.mk contextHeadDefinition rfl contextHeadChecked)
  | .contextTail => some (OperationEntry.mk contextTailDefinition rfl contextTailChecked)
  | .contextEqual => some (OperationEntry.mk contextEqualDefinition rfl contextEqualChecked)
  | .contextAppend => some (OperationEntry.mk contextAppendDefinition rfl contextAppendChecked)
  | .witnessSource => some (OperationEntry.mk witnessSourceDefinition rfl witnessSourceChecked)
  | .witnessTarget => some (OperationEntry.mk witnessTargetDefinition rfl witnessTargetChecked)
  | .witnessCheck => some (OperationEntry.mk witnessCheckDefinition rfl witnessCheckChecked)
  | .proofMode => some (OperationEntry.mk proofModeDefinition rfl proofModeChecked)
  | .proofContext => some (OperationEntry.mk proofContextDefinition rfl proofContextChecked)
  | .proofFormula => some (OperationEntry.mk proofFormulaDefinition rfl proofFormulaChecked)
  | .proofCheck => some (OperationEntry.mk proofCheckDefinition rfl proofCheckChecked)
  | .proofHeight => some (OperationEntry.mk proofHeightDefinition rfl proofHeightChecked)

def alignArguments {left right : Fn} (same : left = right)
    (arguments : (index : Fin (signature.functionArguments left).length) ->
      Tree (signature.functionArguments left)[index]) :
    (index : Fin (signature.functionArguments right).length) ->
      Tree (signature.functionArguments right)[index] := by
  cases same
  exact arguments

def recursiveTree (definition : FunctionDefinition description)
    (arguments : (index : Fin
      (signature.functionArguments definition.function).length) ->
        Tree (signature.functionArguments definition.function)[index]) :
    Tree definition.recursiveSort :=
  cast (congrArg Tree definition.plan.recursive_sort)
    (arguments definition.plan.recursiveArgument)

def parameterEnvironment (definition : FunctionDefinition description)
    (arguments : (index : Fin
      (signature.functionArguments definition.function).length) ->
        Tree (signature.functionArguments definition.function)[index]) :
    TreeEnv description.grammar definition.plan.parameterSorts :=
  TreeEnv.ofValues (grammar := description.grammar)
    definition.plan.parameterSorts fun parameter =>
      cast (congrArg Tree
        (definition.plan.role_sorted
          (definition.plan.parameterArgument parameter) parameter
          (definition.plan.role_parameter parameter)))
        (arguments (definition.plan.parameterArgument parameter))

/-- Graded reference implementation of the checked T04 operations.  Each
step applies the corresponding R12 definition and permits only one lower
rank for helper calls.  The finite ranks are exactly those checked in
`Definitions`; the independent semantic `interpret` above remains available
for executable comparisons. -/
def checkerInterpretZero : (symbol : Fn) ->
    (arguments : (index : Fin
      (signature.functionArguments symbol).length) ->
        Tree (signature.functionArguments symbol)[index]) ->
    Tree (signature.functionResult symbol)
  | .ctor constructor, arguments =>
      .node ({ val := constructor, property := rfl } : description.ConstructorAt _)
        arguments
  | .op operation, _ => emptyTree (operationResult operation)

def checkerInterpretStep
    (previous : (symbol : Fn) ->
      (arguments : (index : Fin
        (signature.functionArguments symbol).length) ->
          Tree (signature.functionArguments symbol)[index]) ->
      Tree (signature.functionResult symbol)) :
    (symbol : Fn) ->
      (arguments : (index : Fin
        (signature.functionArguments symbol).length) ->
          Tree (signature.functionArguments symbol)[index]) ->
      Tree (signature.functionResult symbol)
  | .ctor constructor, arguments =>
      .node ({ val := constructor, property := rfl } : description.ConstructorAt _)
        arguments
  | .op operation, arguments =>
      match operationEntry operation with
      | none => emptyTree (operationResult operation)
      | some entry =>
          let aligned := alignArguments entry.same.symm arguments
          cast (congrArg (fun symbol => Tree (signature.functionResult symbol))
            entry.same)
            (entry.definition.run entry.checked.strict
              { interpret := fun symbol _ arguments =>
                  previous symbol arguments }
              (parameterEnvironment entry.definition aligned)
              (recursiveTree entry.definition aligned))

def checkerInterpret : (fuel : Nat) ->
    (symbol : Fn) ->
      (arguments : (index : Fin
        (signature.functionArguments symbol).length) ->
          Tree (signature.functionArguments symbol)[index]) ->
      Tree (signature.functionResult symbol)
  | 0 => checkerInterpretZero
  | fuel + 1 => checkerInterpretStep (checkerInterpret fuel)

def checkerFrame : KripkeFrame where
  World := Unit
  le := fun _ _ => True
  refl := fun _ => trivial
  trans := fun _ _ => trivial

def checkerModel : KripkeModel SortCode signature where
  frame := checkerFrame
  Carrier := Tree
  functionInterpretation := checkerInterpret 6
  relationInterpretation := fun relation => nomatch relation
  relation_monotone := by intro relation; cases relation

def checkerData : DataRealization description checkerModel where
  carrierEquiv := fun _ =>
    { toFun := fun value => value
      invFun := fun value => value
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  constructor_agrees := by
    intro constructor arguments
    rfl

end Logic.Reasoning.Specification.Propositional.ProofCheck
