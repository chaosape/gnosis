import Logic.Reasoning.Specification.Propositional.Data
import Logic.Reasoning.Declarations.Recursion

/-! Staged internal data for T04.

This grammar contains the propositional carriers, finite permutation evidence,
rule-local verdicts and annotated proof trees for identity, exchange and tensor
right.  It is a separate signature from the T03 permutation family so that
adding proof-tree constructors does not change any checked T03 index. -/

namespace Logic.Reasoning.Specification.Propositional.ProofCheck

open Logic.Reasoning

inductive SortCode where
  | mode
  | formula
  | context
  | label
  | verdict
  | witness
  | proof
  deriving DecidableEq

inductive Constructor where
  | modeFull | modeFree
  | labelZero | labelSucc
  | formulaAtom | formulaOne | formulaTensor | formulaLolli | formulaConj
  | formulaPlus | formulaTop | formulaZero | formulaBang
  | contextNil | contextCons
  | verdictFalse | verdictTrue
  | witnessEmpty | witnessKeep | witnessSwap | witnessTrans
  | proofIdentity | proofExchange | proofTensorRight | proofMalformed
  deriving DecidableEq

inductive Operation where
  | verdictNot | verdictAnd
  | labelIsZero | labelPred | labelEqual | labelAdd | labelMax
  | modeTag | modeEqual
  | formulaTag | formulaData | formulaLeft | formulaRight | formulaBody | formulaEqual
  | contextTag | contextHead | contextTail | contextEqual | contextAppend
  | witnessSource | witnessTarget | witnessCheck
  | proofMode | proofContext | proofFormula | proofCheck | proofHeight
  deriving DecidableEq

inductive Fn where
  | ctor (constructor : Constructor)
  | op (operation : Operation)
  deriving DecidableEq

def Constructor.index : Constructor -> Fin 26
  | .modeFull => 0
  | .modeFree => 1
  | .labelZero => 2
  | .labelSucc => 3
  | .formulaAtom => 4
  | .formulaOne => 5
  | .formulaTensor => 6
  | .formulaLolli => 7
  | .formulaConj => 8
  | .formulaPlus => 9
  | .formulaTop => 10
  | .formulaZero => 11
  | .formulaBang => 12
  | .contextNil => 13
  | .contextCons => 14
  | .verdictFalse => 15
  | .verdictTrue => 16
  | .witnessEmpty => 17
  | .witnessKeep => 18
  | .witnessSwap => 19
  | .witnessTrans => 20
  | .proofIdentity => 21
  | .proofExchange => 22
  | .proofTensorRight => 23
  | .proofMalformed => 24

theorem Constructor.index_injective : Function.Injective Constructor.index := by
  intro left right equal
  cases left <;> cases right <;> simp [Constructor.index] at equal <;> rfl

def Operation.index : Operation -> Fin 28
  | .verdictNot => 0
  | .verdictAnd => 1
  | .labelIsZero => 2
  | .labelPred => 3
  | .labelEqual => 4
  | .labelAdd => 5
  | .labelMax => 6
  | .modeTag => 7
  | .modeEqual => 8
  | .formulaTag => 9
  | .formulaData => 10
  | .formulaLeft => 11
  | .formulaRight => 12
  | .formulaBody => 13
  | .formulaEqual => 14
  | .contextTag => 15
  | .contextHead => 16
  | .contextTail => 17
  | .contextEqual => 18
  | .contextAppend => 19
  | .witnessSource => 20
  | .witnessTarget => 21
  | .witnessCheck => 22
  | .proofMode => 23
  | .proofContext => 24
  | .proofFormula => 25
  | .proofCheck => 26
  | .proofHeight => 27

theorem Operation.index_injective : Function.Injective Operation.index := by
  intro left right equal
  cases left <;> cases right <;> simp [Operation.index] at equal <;> rfl

def functionId : Fn -> Nat
  | .ctor constructor => constructor.index.val
  | .op operation => 100 + operation.index.val

theorem functionId_injective_aux : Function.Injective functionId := by
  intro left right equal
  cases left with
  | ctor left =>
      cases right with
      | ctor right =>
          have values : left.index.val = right.index.val := by
            simpa [functionId] using equal
          exact congrArg Fn.ctor
            (Constructor.index_injective (Fin.ext values))
      | op right =>
          have leftBound := left.index.isLt
          have rightBound := right.index.isLt
          simp [functionId] at equal
          omega
  | op left =>
      cases right with
      | ctor right =>
          have leftBound := left.index.isLt
          have rightBound := right.index.isLt
          simp [functionId] at equal
          omega
      | op right =>
          have values : left.index.val = right.index.val := by
            simpa [functionId] using equal
          exact congrArg Fn.op
            (Operation.index_injective (Fin.ext values))

def constructorFields : Constructor -> List SortCode
  | .modeFull | .modeFree => []
  | .labelZero => []
  | .labelSucc => [.label]
  | .formulaAtom => [.label]
  | .formulaOne | .formulaTop | .formulaZero => []
  | .formulaTensor | .formulaLolli | .formulaConj | .formulaPlus =>
      [.formula, .formula]
  | .formulaBang => [.formula]
  | .contextNil => []
  | .contextCons => [.formula, .context]
  | .verdictFalse | .verdictTrue => []
  | .witnessEmpty => []
  | .witnessKeep => [.formula, .witness]
  | .witnessSwap => [.formula, .formula, .witness]
  | .witnessTrans => [.context, .witness, .witness]
  | .proofIdentity | .proofMalformed => [.mode, .context, .formula]
  | .proofExchange => [.mode, .context, .formula, .proof, .witness]
  | .proofTensorRight => [.mode, .context, .formula, .proof, .proof]

def constructorResult : Constructor -> SortCode
  | .modeFull | .modeFree => .mode
  | .labelZero | .labelSucc => .label
  | .formulaAtom | .formulaOne | .formulaTensor | .formulaLolli |
      .formulaConj | .formulaPlus | .formulaTop | .formulaZero |
      .formulaBang => .formula
  | .contextNil | .contextCons => .context
  | .verdictFalse | .verdictTrue => .verdict
  | .witnessEmpty | .witnessKeep | .witnessSwap | .witnessTrans => .witness
  | .proofIdentity | .proofExchange | .proofTensorRight |
      .proofMalformed => .proof

def operationFields : Operation -> List SortCode
  | .verdictNot => [.verdict]
  | .verdictAnd => [.verdict, .verdict]
  | .labelIsZero | .labelPred => [.label]
  | .labelEqual | .labelAdd | .labelMax => [.label, .label]
  | .modeTag => [.mode]
  | .modeEqual => [.mode, .mode]
  | .formulaTag | .formulaData | .formulaLeft | .formulaRight | .formulaBody => [.formula]
  | .formulaEqual => [.formula, .formula]
  | .contextTag | .contextHead | .contextTail => [.context]
  | .contextEqual | .contextAppend => [.context, .context]
  | .witnessSource | .witnessTarget | .witnessCheck => [.witness]
  | .proofMode | .proofContext => [.proof]
  | .proofFormula => [.proof]
  | .proofCheck | .proofHeight => [.proof]

def operationResult : Operation -> SortCode
  | .verdictNot | .verdictAnd | .labelIsZero | .labelEqual | .formulaEqual |
      .modeEqual | .contextEqual | .witnessCheck | .proofCheck => .verdict
  | .labelPred | .labelAdd | .labelMax | .modeTag | .formulaTag |
      .formulaData | .contextTag => .label
  | .formulaLeft | .formulaRight | .formulaBody | .contextHead => .formula
  | .contextTail | .contextAppend | .proofContext => .context
  | .proofMode => .mode
  | .proofFormula => .formula
  | .witnessSource | .witnessTarget => .context
  | .proofHeight => .label

abbrev signature : Signature SortCode where
  Function := Fn
  Relation := Empty
  functionId := functionId
  relationId := fun relation => nomatch relation
  functionArguments
    | .ctor constructor => constructorFields constructor
    | .op operation => operationFields operation
  functionResult
    | .ctor constructor => constructorResult constructor
    | .op operation => operationResult operation
  relationArguments := fun relation => nomatch relation
  functionId_injective := by
    intro left right equal
    exact functionId_injective_aux equal
  relationId_injective := by intro relation; cases relation

abbrev description : DataDescription SortCode signature where
  Constructor := Constructor
  function := fun constructor => (Fn.ctor constructor : Fn)
  function_injective := by
    intro left right equal
    exact Fn.ctor.inj equal

abbrev Expr := Term signature

universe u

abbrev at0 {P : Fin 0 -> Sort u} : forall index, P index := fun index =>
  nomatch index

abbrev at1 {P : Fin 1 -> Sort u} (a : P 0) : forall index, P index
  | Fin.mk 0 _ => a

abbrev at2 {P : Fin 2 -> Sort u} (a : P 0) (b : P 1) : forall index, P index
  | Fin.mk 0 _ => a
  | Fin.mk 1 _ => b

abbrev at3 {P : Fin 3 -> Sort u} (a : P 0) (b : P 1) (c : P 2) :
    forall index, P index
  | Fin.mk 0 _ => a
  | Fin.mk 1 _ => b
  | Fin.mk 2 _ => c

abbrev at5 {P : Fin 5 -> Sort u} (a : P 0) (b : P 1) (c : P 2)
    (d : P 3) (e : P 4) : forall index, P index
  | Fin.mk 0 _ => a
  | Fin.mk 1 _ => b
  | Fin.mk 2 _ => c
  | Fin.mk 3 _ => d
  | Fin.mk 4 _ => e

def nil {V : List SortCode} : Expr V .context :=
  Term.apply (signature := signature) (Fn.ctor .contextNil) at0

def cons {V : List SortCode} (head : Expr V .formula) (tail : Expr V .context) :
    Expr V .context :=
  Term.apply (signature := signature) (Fn.ctor .contextCons) (at2 head tail)

def modeFull {V : List SortCode} : Expr V .mode :=
  Term.apply (signature := signature) (Fn.ctor .modeFull) at0
def modeFree {V : List SortCode} : Expr V .mode :=
  Term.apply (signature := signature) (Fn.ctor .modeFree) at0

def labelZero {V : List SortCode} : Expr V .label :=
  Term.apply (signature := signature) (Fn.ctor .labelZero) at0
def labelSucc {V : List SortCode} (previous : Expr V .label) : Expr V .label :=
  Term.apply (signature := signature) (Fn.ctor .labelSucc) (at1 previous)

def formulaAtom {V : List SortCode} (label : Expr V .label) : Expr V .formula :=
  Term.apply (signature := signature) (Fn.ctor .formulaAtom) (at1 label)
def formulaOne {V : List SortCode} : Expr V .formula :=
  Term.apply (signature := signature) (Fn.ctor .formulaOne) at0
def formulaTensor {V : List SortCode} (left right : Expr V .formula) :
    Expr V .formula :=
  Term.apply (signature := signature) (Fn.ctor .formulaTensor) (at2 left right)
def formulaLolli {V : List SortCode} (domain codomain : Expr V .formula) :
    Expr V .formula :=
  Term.apply (signature := signature) (Fn.ctor .formulaLolli) (at2 domain codomain)
def formulaConj {V : List SortCode} (left right : Expr V .formula) :
    Expr V .formula :=
  Term.apply (signature := signature) (Fn.ctor .formulaConj) (at2 left right)
def formulaPlus {V : List SortCode} (left right : Expr V .formula) :
    Expr V .formula :=
  Term.apply (signature := signature) (Fn.ctor .formulaPlus) (at2 left right)
def formulaTop {V : List SortCode} : Expr V .formula :=
  Term.apply (signature := signature) (Fn.ctor .formulaTop) at0
def formulaZero {V : List SortCode} : Expr V .formula :=
  Term.apply (signature := signature) (Fn.ctor .formulaZero) at0
def formulaBang {V : List SortCode} (body : Expr V .formula) : Expr V .formula :=
  Term.apply (signature := signature) (Fn.ctor .formulaBang) (at1 body)

def verdictFalse {V : List SortCode} : Expr V .verdict :=
  Term.apply (signature := signature) (Fn.ctor .verdictFalse) at0
def verdictTrue {V : List SortCode} : Expr V .verdict :=
  Term.apply (signature := signature) (Fn.ctor .verdictTrue) at0

def witnessEmpty {V : List SortCode} : Expr V .witness :=
  Term.apply (signature := signature) (Fn.ctor .witnessEmpty) at0
def witnessKeep {V : List SortCode} (head : Expr V .formula) (tail : Expr V .witness) :
    Expr V .witness :=
  Term.apply (signature := signature) (Fn.ctor .witnessKeep) (at2 head tail)
def witnessSwap {V : List SortCode} (first second : Expr V .formula)
    (tail : Expr V .witness) : Expr V .witness :=
  Term.apply (signature := signature) (Fn.ctor .witnessSwap) (at3 first second tail)
def witnessTrans {V : List SortCode} (middle : Expr V .context)
    (left right : Expr V .witness) : Expr V .witness :=
  Term.apply (signature := signature) (Fn.ctor .witnessTrans) (at3 middle left right)

def proofIdentity {V : List SortCode} (mode : Expr V .mode)
    (context : Expr V .context) (formula : Expr V .formula) : Expr V .proof :=
  Term.apply (signature := signature) (Fn.ctor .proofIdentity) (at3 mode context formula)
def proofExchange {V : List SortCode} (mode : Expr V .mode)
    (context : Expr V .context) (formula : Expr V .formula)
    (child : Expr V .proof) (witness : Expr V .witness) : Expr V .proof :=
  Term.apply (signature := signature) (Fn.ctor .proofExchange)
    (at5 mode context formula child witness)
def proofTensorRight {V : List SortCode} (mode : Expr V .mode)
    (context : Expr V .context) (formula : Expr V .formula)
    (left right : Expr V .proof) : Expr V .proof :=
  Term.apply (signature := signature) (Fn.ctor .proofTensorRight)
    (at5 mode context formula left right)
def proofMalformed {V : List SortCode} (mode : Expr V .mode)
    (context : Expr V .context) (formula : Expr V .formula) : Expr V .proof :=
  Term.apply (signature := signature) (Fn.ctor .proofMalformed)
    (at3 mode context formula)

def ctorCall (constructor : Constructor) {V : List SortCode}
    (arguments : (index : Fin (constructorFields constructor).length) ->
      Expr V (constructorFields constructor)[index]) :
    Expr V (constructorResult constructor) :=
  Term.apply (signature := signature) (Fn.ctor constructor) arguments

def opCall (operation : Operation) {V : List SortCode}
    (arguments : (index : Fin (operationFields operation).length) ->
      Expr V (operationFields operation)[index]) :
    Expr V (operationResult operation) :=
  Term.apply (signature := signature) (Fn.op operation) arguments

def field {V : List SortCode} (scope : List SortCode) (index : Fin scope.length) :
    Expr (scope ++ V) scope[index] := .var (Var.inPrefix scope index)

end Logic.Reasoning.Specification.Propositional.ProofCheck
