import Language.Core
import Language.ProgramLogic

/-! Initial SL control for the typed imperative AST.

The machine uses resolved variable indices. Bindings still retain names in
the environment tree so that the initial `rngOpen` fragment can share one
representation. The new family extends the checked first fragment without
changing its slots. Pure expression evaluation and local statement steps are
defined as positive clauses. Each successful local step leaves the API state
unchanged and emits no external event. -/

namespace Gnosis.Language.ProgramMachine

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot Template)
open Gnosis.Libraries
open Gnosis.Libraries.Object
open Gnosis.Libraries.Api
open Gnosis.Libraries.Services
open Gnosis.Language.ApiCode
open Gnosis.Language.ProgramLogic

abbrev SourceExpr := _root_.Gnosis.Language.Expr
abbrev SourceStmt := _root_.Gnosis.Language.Stmt
abbrev SourceTy := _root_.Gnosis.Language.Ty
abbrev SourceUnOp := _root_.Gnosis.Language.UnOp
abbrev SourceBinOp := _root_.Gnosis.Language.BinOp
abbrev SourceBuiltin := _root_.Gnosis.Language.Builtin
abbrev TemplateExpr := Gnosis.Libraries.Api.Expr

mutual

/-- Expressions after lexical resolution to de Bruijn indices. -/
inductive RExpr where
  | var (index : Nat)
  | unit
  | boolLit (value : Bool)
  | i32Lit (value : Int32)
  | i64Lit (value : Int64)
  | u32Lit (value : UInt32)
  | null
  | unary (op : SourceUnOp) (arg : RExpr)
  | binary (op : SourceBinOp) (left right : RExpr)
  | builtin (op : SourceBuiltin) (args : List RExpr)

/-- Statements after lexical resolution. -/
inductive RStmt where
  | bind (name : String) (value : RExpr) (body : RStmt)
  | local (name : String) (ty : SourceTy) (initial : RExpr) (body : RStmt)
  | assign (index : Nat) (value : RExpr)
  | effect (value : RExpr) (body : RStmt)
  | return (value : RExpr)
  | ite (condition : RExpr) (thenBranch elseBranch : RStmt)
  | whileDo (condition : RExpr) (body after : RStmt)
  | seq (first second : RStmt)

end

def lookupIndex : List String -> String -> Option Nat
  | [], _ => none
  | name :: rest, sought =>
      if name == sought then some 0
      else (lookupIndex rest sought).map Nat.succ

mutual

def resolveExpr (context : List String) : SourceExpr -> Option RExpr
  | .var name => (lookupIndex context name).map RExpr.var
  | .unit => some .unit
  | .boolLit value => some (.boolLit value)
  | .i32Lit value => some (.i32Lit value)
  | .i64Lit value => some (.i64Lit value)
  | .u32Lit value => some (.u32Lit value)
  | .null => some .null
  | .unary op arg => (resolveExpr context arg).map (.unary op)
  | .binary op left right => do
      let left' <- resolveExpr context left
      let right' <- resolveExpr context right
      pure (.binary op left' right')
  | .builtin op args => (resolveExprList context args).map (.builtin op)
  -- The original service theory has no general file descriptors.
  | .stream _ _ => none

def resolveExprList (context : List String) : List SourceExpr -> Option (List RExpr)
  | [] => some []
  | expression :: rest => do
      let expression' <- resolveExpr context expression
      let rest' <- resolveExprList context rest
      pure (expression' :: rest')

def resolveStmt (context : List String) : SourceStmt -> Option RStmt
  | .invoke .. | .unresolved => none
  | .discard _ => none
  | .bind name value body => do
      let value' <- resolveExpr context value
      let body' <- resolveStmt (name :: context) body
      pure (.bind name value' body')
  | .local name ty initial body => do
      let initial' <- resolveExpr context initial
      let body' <- resolveStmt (name :: context) body
      pure (.local name ty initial' body')
  | .assign name value => do
      let index <- lookupIndex context name
      let value' <- resolveExpr context value
      pure (.assign index value')
  | .effect value body => do
      let value' <- resolveExpr context value
      let body' <- resolveStmt context body
      pure (.effect value' body')
  | .return value => (resolveExpr context value).map RStmt.return
  | .ite condition thenBranch elseBranch => do
      let condition' <- resolveExpr context condition
      let then' <- resolveStmt context thenBranch
      let else' <- resolveStmt context elseBranch
      pure (.ite condition' then' else')
  | .whileDo condition body after => do
      let condition' <- resolveExpr context condition
      let body' <- resolveStmt context body
      let after' <- resolveStmt context after
      pure (.whileDo condition' body' after')
  | .seq first second => do
      let first' <- resolveStmt context first
      let second' <- resolveStmt context second
      pure (.seq first' second')

end

def unOpTag : SourceUnOp -> Nat
  | .i32LtZero => 0
  | .i32GeZero => 1
  | .i32EqZero => 2
  | .i32SgtZero => 3
  | .i32ToI64 => 4
  | .i64Neg => 5
  | .i64SltZero => 6
  | .i64SgtZero => 7
  | .ptrIsNull => 8
  | .boolNot => 9

def binOpTag : SourceBinOp -> Nat
  | .u32Sub => 0
  | .u32Eq => 1
  | .i32Add => 2
  | .i32Sub => 3
  | .i64Add => 4
  | .i64Sub => 5
  | .i64Ule => 6
  | .i64Eq => 7

def builtinTag : SourceBuiltin -> Nat
  | .rngOpen => 0
  | .rngDraw => 1
  | .drawIsOk => 2
  | .drawValue => 3
  | .rngClose => 4
  | .allocNode => 5
  | .releaseNode => 6
  | .loadValue => 7
  | .storeValue => 8
  | .loadNext => 9
  | .storeNext => 10
  | .decimal => 11
  | .bytesLength => 12
  | .bytesDrop => 13
  | .stdoutWrite => 14
  | .memory (.octets n) => n + 26
  | .memory op => op.ctorIdx + 15

def tyTag : SourceTy -> Nat
  | .unit => 0
  | .bool => 1
  | .i32 => 2
  | .i64 => 3
  | .u32 => 4
  | .ptr => 5
  | .draw => 6
  | .bytes => 7

mutual

def rExprCode : RExpr -> Data
  | .var index => taggedCode 0 (natCode index)
  | .unit => taggedCode 1 .leaf
  | .boolLit value => taggedCode 2 (taggedCode (if value then 1 else 0) .leaf)
  | .i32Lit value => taggedCode 3 (ApiCode.int32 value)
  | .i64Lit value => taggedCode 4 (ApiCode.int64 value)
  | .u32Lit value => taggedCode 5 (ApiCode.uint32 value)
  | .null => taggedCode 6 .leaf
  | .unary op arg =>
      taggedCode 7 (.fork (.fork .leaf (natCode (unOpTag op))) (rExprCode arg))
  | .binary op left right =>
      taggedCode 8 (.fork (.fork .leaf (natCode (binOpTag op)))
        (.fork (rExprCode left) (rExprCode right)))
  | .builtin op args =>
      taggedCode 9 (.fork (.fork .leaf (natCode (builtinTag op)))
        (rExprListCode args))

def rExprListCode : List RExpr -> Data
  | [] => .leaf
  | expression :: rest => .fork (rExprCode expression) (rExprListCode rest)

end

def allocNodeExpression : Data :=
  rExprCode (.builtin .allocNode [])

def rngOpenExpression : Data :=
  rExprCode (.builtin .rngOpen [])

def rStmtCode : RStmt -> Data
  | .bind name value body =>
      taggedCode 20 (.fork (stringCode name) (.fork (rExprCode value) (rStmtCode body)))
  | .local name ty initial body =>
      taggedCode 21 (.fork (stringCode name)
        (.fork (natCode (tyTag ty)) (.fork (rExprCode initial) (rStmtCode body))))
  | .assign index value =>
      taggedCode 22 (.fork (natCode index) (rExprCode value))
  | .effect value body =>
      taggedCode 23 (.fork (rExprCode value) (rStmtCode body))
  | .return value => taggedCode 24 (rExprCode value)
  | .ite condition thenBranch elseBranch =>
      taggedCode 25 (.fork (rExprCode condition)
        (.fork (rStmtCode thenBranch) (rStmtCode elseBranch)))
  | .whileDo condition body after =>
      taggedCode 26 (.fork (rExprCode condition)
        (.fork (rStmtCode body) (rStmtCode after)))
  | .seq first second =>
      taggedCode 27 (.fork (rStmtCode first) (rStmtCode second))

/-- Restore the outer environment before resuming a sequence or loop.
The body can update older bindings, so saving the old environment here
would incorrectly undo writes. -/
def scopeCont (rest : Data) := taggedCode 102 rest

def sequenceCont (second : RStmt) (rest : Data) : Data :=
  taggedCode 100 (.fork (rStmtCode second) rest)

def whileCont (condition : RExpr) (body after : RStmt) (rest : Data) : Data :=
  taggedCode 101 (.fork (rExprCode condition)
    (.fork (rStmtCode body) (.fork (rStmtCode after) rest)))

def statementControl (statement : RStmt) (continuation : Data) : Data :=
  taggedCode 40 (.fork (rStmtCode statement) continuation)

def unitControl (continuation : Data) : Data :=
  taggedCode 41 continuation

def returnedOutcome (value : Data) : Data := taggedCode 1 value

def returnedCode (value : Data) (env : Data) (state : ApiState) : Data :=
  .fork .leaf (.fork env (.fork (ApiCode.state state) (returnedOutcome value)))

def failedOutcome (reason : Data) : Data := taggedCode 2 reason

def failedCode (reason : Data) (env : Data) (state : ApiState) : Data :=
  .fork .leaf (.fork env (.fork (ApiCode.state state) (failedOutcome reason)))

def someValue (value : Data) : Data := .fork .leaf value

def pairData (left right : Data) : Data := .fork left right

def pack3Data (first second third : Data) : Data :=
  .fork first (.fork second third)

def pack4Data (first second third fourth : Data) : Data :=
  .fork first (.fork second (.fork third fourth))

def consData (head tail : Data) : Data := .fork head tail

def envBind (name value env : Data) : Data := .fork (.fork name value) env

def evalCode (expression env : Data) (value : Data) : Data :=
  .fork expression (.fork env (someValue value))

abbrev machineSlots : Slots := [[U], [U], [U], [U], [U]]
def relations : Slots := ProgramLogic.relations ++ machineSlots

def execSlot : Slot relations [U] := Slots.right ProgramLogic.relations .here
def evalSlot : Slot relations [U] := Slots.right ProgramLogic.relations (.there .here)
def envLookupSlot : Slot relations [U] := Slots.right ProgramLogic.relations (.there (.there .here))
def envUpdateSlot : Slot relations [U] :=
  Slots.right ProgramLogic.relations (.there (.there (.there .here)))

def requestSlot : Slot relations [U] :=
  Slots.right ProgramLogic.relations (.there (.there (.there (.there .here))))

def baseControlSlot : Slot relations [U] :=
  Slots.left machineSlots ProgramLogic.controlSlot

def baseServiceStepSlot : Slot relations [U] :=
  Slots.left machineSlots
    (Slots.left [[U]] Services.stepSlot)

def exists1 {G : Scope}
    (body : Body relations (U :: G)) : Body relations G :=
  Body.someValue body

def exists2 {G : Scope}
    (body : Body relations (U :: U :: G)) : Body relations G :=
  Body.someValue (Body.someValue body)

def exists3 {G : Scope}
    (body : Body relations (U :: U :: U :: G)) : Body relations G :=
  Body.someValue (Body.someValue (Body.someValue body))

def exists4 {G : Scope}
    (body : Body relations (U :: U :: U :: U :: G)) : Body relations G :=
  Body.someValue (Body.someValue (Body.someValue (Body.someValue body)))

def exists5 {G : Scope}
    (body : Body relations (U :: U :: U :: U :: U :: G)) : Body relations G :=
  Body.someValue <| Body.someValue <| Body.someValue <|
  Body.someValue <| Body.someValue body

def exists6 {G : Scope}
    (body : Body relations (U :: U :: U :: U :: U :: U :: G)) : Body relations G :=
  Body.someValue <| Body.someValue <| Body.someValue <|
  Body.someValue <| Body.someValue <| Body.someValue body

def exists7 {G : Scope}
    (body : Body relations (U :: U :: U :: U :: U :: U :: U :: G)) : Body relations G :=
  Body.someValue <| Body.someValue <| Body.someValue <|
  Body.someValue <| Body.someValue <| Body.someValue <| Body.someValue body

def exists8 {G : Scope}
    (body : Body relations
      (U :: U :: U :: U :: U :: U :: U :: U :: G)) : Body relations G :=
  Body.someValue <| Body.someValue <| Body.someValue <| Body.someValue <|
  Body.someValue <| Body.someValue <| Body.someValue <| Body.someValue body

def exists9 {G : Scope}
    (body : Body relations
      (U :: U :: U :: U :: U :: U :: U :: U :: U :: G)) : Body relations G :=
  Body.someValue <| Body.someValue <| Body.someValue <| Body.someValue <|
  Body.someValue <| Body.someValue <| Body.someValue <| Body.someValue <|
  Body.someValue body

def envLookupBody : Body relations [U] :=
  let head : Body relations [U] :=
    exists5
      (Body.both
        (Body.equal v5 (Services.pack3 v4 v3 v0))
        (Body.both
          (Body.equal v3 Services.leaf)
          (Body.equal v4 (Services.cons (Services.pair v2 v0) v1))))
  let rest : Body relations [U] :=
    exists7
      (Body.both
        (Body.equal v7 (Services.pack3 v6 v5 v0))
        (Body.both
          (Body.equal v6 (Services.cons (Services.pair v3 v2) v1))
          (Body.both
            (Body.equal v5 (Services.fork Services.leaf v4))
            (Body.call envLookupSlot (Services.pack3 v1 v4 v0)))))
  Body.either head rest

def envUpdateBody : Body relations [U] :=
  let head : Body relations [U] :=
    exists7
      (Body.both
        (Body.equal v7 (Services.pack4 v6 v5 v4 v3))
        (Body.both
          (Body.equal v5 Services.leaf)
          (Body.both
            (Body.equal v6 (Services.cons (Services.pair v2 v1) v0))
            (Body.equal v3 (Services.cons (Services.pair v2 v4) v0)))))
  let rest : Body relations [U] :=
    exists9
      (Body.both
        (Body.equal v9 (Services.pack4 v8 v7 v6 v5))
        (Body.both
          (Body.equal v7 (Services.fork Services.leaf v4))
          (Body.both
            (Body.equal v8 (Services.cons (Services.pair v3 v2) v1))
            (Body.both
              (Body.equal v5 (Services.cons (Services.pair v3 v2) v0))
              (Body.call envUpdateSlot (Services.pack4 v1 v4 v6 v0))))))
  Body.either head rest

def evalConstantBody (identifier value : Data) : Body relations [U] :=
  exists1
    (Body.equal v1
      (Services.pack3 (Services.quote identifier) v0
        (Services.some (Services.quote value))))

def evalVariableBody : Body relations [U] :=
  exists3
    (Body.both
      (Body.equal v3
        (Services.pack3 (Body.tag 0 v2) v1 (Services.some v0)))
      (Body.call envLookupSlot (Services.pack3 v1 v2 v0)))

def builtinExpr {G : Scope} (op : SourceBuiltin) (args : TemplateExpr G) :=
  Body.tag 9 (Services.pair (Services.some (Services.quote (natCode (builtinTag op)))) args)

/-- Match the constructor of a value computed by a subexpression.
A pattern can inspect one layer of a numeric or tagged payload. Its
remaining tree, if any, can also occur in the result. -/
def literalBody (code result : Nat) : Body relations [U] :=
  exists2 (.equal v2 (Services.pack3 (Body.tag code v1) v0
    (Services.some (Body.tag result v1))))

abbrev Pattern := TemplateExpr [U,U,U,U] -> TemplateExpr [U,U,U,U]

def unaryPattern (op : SourceUnOp) (arg result : Pattern) : Body relations [U] :=
  exists3 (.both
    (.equal v3 (Services.pack3
      (Body.tag 7 (Services.pair (Services.some (Services.quote (natCode (unOpTag op)))) v2))
      v1 (Services.some (result v0))))
    (.call evalSlot (Services.pack3 v2 v1 (Services.some (arg v0)))))

def drawPattern (op : SourceBuiltin) (arg result : Pattern) : Body relations [U] :=
  exists3 (.both
    (.equal v3 (Services.pack3
      (builtinExpr op (Services.cons v2 Services.nil)) v1 (Services.some (result v0))))
    (.call evalSlot (Services.pack3 v2 v1 (Services.some (Body.tag 6 (arg v0))))))

def u32Pattern (op : SourceBinOp) (literal : UInt32) (arg result : Pattern) :
    Body relations [U] :=
  exists3 (.both
    (.equal v3 (Services.pack3
      (Body.tag 8 (Services.pair (Services.some (Services.quote (natCode (binOpTag op))))
        (Services.pair v2 (Services.quote (rExprCode (.u32Lit literal))))))
      v1 (Services.some (result v0))))
    (.call evalSlot (Services.pack3 v2 v1 (Services.some (Body.tag 4 (arg v0))))))

def constantPattern (v : Value) : Pattern := fun _ => Services.quote (valueCode v)

/-- Tests and conversions used by the launch and traversal loops.
Only the positive case of decrement is included. Wraparound at zero
is outside this fragment. -/
def computedBody : Body relations [U] :=
  let yes := constantPattern (.bool true)
  let no := constantPattern (.bool false)
  let pos := fun x => Services.nonnegativeInt (Services.some x)
  let neg := fun x => Services.negativeInt x
  let zero := constantPattern (.i32 0)
  .either (literalBody 3 2) <|
  .either (literalBody 4 3) <|
  .either (literalBody 5 4) <|
  .either (unaryPattern .boolNot yes no) <|
  .either (unaryPattern .boolNot no yes) <|
  .either (unaryPattern .ptrIsNull (constantPattern (.ptr Ptr.null)) yes) <|
  .either (unaryPattern .ptrIsNull (fun x => Body.tag 5 (Services.some x)) no) <|
  .either (unaryPattern .i32LtZero (fun x => Body.tag 2 (neg x)) yes) <|
  .either (unaryPattern .i32LtZero (fun x => Body.tag 2 (Services.nonnegativeInt x)) no) <|
  .either (unaryPattern .i32EqZero zero yes) <|
  .either (unaryPattern .i32EqZero (fun x => Body.tag 2 (neg x)) no) <|
  .either (unaryPattern .i32EqZero (fun x => Body.tag 2 (pos x)) no) <|
  .either (unaryPattern .i32ToI64 (Body.tag 2) (Body.tag 3)) <|
  .either (unaryPattern .i64SgtZero (constantPattern (.i64 0)) no) <|
  .either (unaryPattern .i64SgtZero (fun x => Body.tag 3 (neg x)) no) <|
  .either (unaryPattern .i64SgtZero (fun x => Body.tag 3 (pos x)) yes) <|
  .either (u32Pattern .u32Eq 0 (fun _ => Services.leaf) yes) <|
  .either (u32Pattern .u32Eq 0 Services.some no) <|
  .either (u32Pattern .u32Sub 1 Services.some (Body.tag 4)) <|
  .either (drawPattern .drawIsOk Services.some yes) <|
  .either (drawPattern .drawIsOk (fun _ => Services.quote (ApiCode.drawResult .error)) no)
    (drawPattern .drawValue Services.some (Body.tag 2))

def evalBody : Body relations [U] :=
  let variableBody := evalVariableBody
  let constUnit := evalConstantBody (taggedCode 1 .leaf) (valueCode .unit)
  let constTrue := evalConstantBody (taggedCode 2 (taggedCode 1 .leaf)) (valueCode (.bool true))
  let constFalse := evalConstantBody
    (taggedCode 2 (.fork .leaf .leaf)) (valueCode (.bool false))
  let constNull := evalConstantBody (taggedCode 6 .leaf) (valueCode (.ptr Ptr.null))
  Body.either variableBody <|
  Body.either constUnit <|
  Body.either constTrue <|
  Body.either constFalse <|
  Body.either constNull computedBody

def runningExpr {G : Scope}
    (control env state : TemplateExpr G) : TemplateExpr G :=
  Services.pack4 control env state Services.leaf

def transitionExpr {G : Scope}
    (before event after : TemplateExpr G) : TemplateExpr G :=
  Services.pack3 before event after

def statementControlExpr {G : Scope}
    (statement continuation : TemplateExpr G) : TemplateExpr G :=
  Body.tag 40 (Services.pair statement continuation)

def unitControlExpr {G : Scope} (continuation : TemplateExpr G) : TemplateExpr G :=
  Body.tag 41 continuation

def sequenceContExpr {G : Scope}
    (second rest : TemplateExpr G) : TemplateExpr G :=
  Body.tag 100 (Services.pair second rest)

def whileContExpr {G : Scope}
    (condition body after rest : TemplateExpr G) : TemplateExpr G :=
  Body.tag 101 <|
    Services.pair condition <|
      Services.pair body (Services.pair after rest)

def returnedExpr {G : Scope}
    (value env state : TemplateExpr G) : TemplateExpr G :=
  Services.pair Services.leaf <|
    Services.pair env <|
      Services.pair state (Body.tag 1 value)

def failedExpr {G : Scope}
    (reason env state : TemplateExpr G) : TemplateExpr G :=
  Services.pair Services.leaf <|
    Services.pair env <|
      Services.pair state (Body.tag 2 reason)

def exists10 {G : Scope}
    (body : Body relations (U :: U :: U :: U :: U :: U :: U :: U :: U :: U :: G)) :
    Body relations G :=
  .someValue (ProgramMachine.exists9 body)

/-- A request relates a source expression, environment, event and return
value. The enclosing control step checks the event against the API state. -/
def readRequest (op : SourceBuiltin) (argTag eventTag resultTag : Nat) : Body relations [U] :=
  exists4 (.both
    (.equal v4 (Services.pack4
      (builtinExpr op (Services.cons v3 Services.nil)) v2
      (Services.event eventTag (Services.pair v1 v0)) (Body.tag resultTag v0)))
    (.call evalSlot (Services.pack3 v3 v2 (Services.some (Body.tag argTag v1)))))

def storeRequest (op : SourceBuiltin) (argTag eventTag : Nat) : Body relations [U] :=
  exists5 (.both
    (.equal v5 (Services.pack4
      (builtinExpr op (Services.cons v4 (Services.cons v3 Services.nil))) v2
      (Services.event eventTag (Services.pair v1 v0)) (Services.quote (valueCode .unit))))
    (.both
      (.call evalSlot (Services.pack3 v4 v2 (Services.some (Body.tag 5 v1))))
      (.call evalSlot (Services.pack3 v3 v2 (Services.some (Body.tag argTag v0))))))

def releaseRequest : Body relations [U] :=
  exists3 (.both
    (.equal v3 (Services.pack4
      (builtinExpr .releaseNode (Services.cons v2 Services.nil)) v1
      (Services.event 7 v0) (Services.quote (valueCode .unit))))
    (.call evalSlot (Services.pack3 v2 v1 (Services.some (Body.tag 5 v0)))))

/-- The API step checks the sign of the open result and the handle.
This relation binds the very same status to the caller. -/
def nullaryRequest : Body relations [U] :=
  .either (exists3 (.equal v3
    (Services.pack4 (Services.quote rngOpenExpression) v2
      (Services.event 0 (Services.pair v1 v0)) (Body.tag 2 v1)))) <|
  .either (exists1 (.equal v1
    (Services.pack4 (Services.quote allocNodeExpression) v0
      (Services.event 1 Services.nil) (Body.tag 5 Services.leaf))))
    (exists2 (.equal v2
      (Services.pack4 (Services.quote allocNodeExpression) v1
        (Services.event 1 (Services.some v0)) (Body.tag 5 v0))))

def requestBody : Body relations [U] :=
  .either nullaryRequest <|
  .either (readRequest .rngDraw 2 2 6) <|
  .either (readRequest .rngClose 2 8 2) <|
  .either (readRequest .loadValue 5 5 2) <|
  .either (readRequest .loadNext 5 6 5) <|
  .either (readRequest .stdoutWrite 7 9 3) <|
  .either (storeRequest .storeValue 2 3) <|
  .either (storeRequest .storeNext 5 4) releaseRequest

def bindRequest : Body relations [U] :=
  exists10 (.both
    (.equal v10 (transitionExpr
      (runningExpr (statementControlExpr (Body.tag 20 (Services.pack3 v9 v8 v7)) v6) v5 v4)
      (Services.pair v2 v1)
      (runningExpr (statementControlExpr v7 (Body.tag 102 v6))
        (Services.cons (Services.pair v9 v0) v5) v3)))
    (.both
      (.call requestSlot (Services.pack4 v8 v5 (Services.pair v2 v1) v0))
      (.call baseServiceStepSlot (Services.pack3 v4 (Services.pair v2 v1) v3))))

def effectRequest : Body relations [U] :=
  exists9 (.both
    (.equal v9 (transitionExpr
      (runningExpr (statementControlExpr (Body.tag 23 (Services.pair v8 v7)) v6) v5 v4)
      (Services.pair v2 v1)
      (runningExpr (statementControlExpr v7 v6) v5 v3)))
    (.both
      (.call requestSlot (Services.pack4 v8 v5 (Services.pair v2 v1) v0))
      (.call baseServiceStepSlot (Services.pack3 v4 (Services.pair v2 v1) v3))))

def execBody : Body relations [U] :=
  let base := Body.call baseControlSlot v0
  let bind : Body relations [U] :=
    exists7
      (Body.both
        (Body.equal v7
          (transitionExpr
            (runningExpr
              (statementControlExpr
                (Body.tag 20 (Services.pair v6 (Services.pair v5 v4))) v3)
              v2 v1)
            Services.leaf
            (runningExpr (statementControlExpr v4 (Body.tag 102 v3))
              (Services.cons (Services.pair v6 v0) v2) v1)))
        (Body.call evalSlot (Services.pack3 v5 v2 (Services.some v0))))
  let localBind : Body relations [U] :=
    exists8
      (Body.both
        (Body.equal v8
          (transitionExpr
            (runningExpr
              (statementControlExpr
                (Body.tag 21 <|
                  Services.pair v7 <|
                    Services.pair v6 <|
                      Services.pair v5 v4) v3)
              v2 v1)
            Services.leaf
            (runningExpr (statementControlExpr v4 (Body.tag 102 v3))
              (Services.cons (Services.pair v7 v0) v2) v1)))
        (Body.call evalSlot (Services.pack3 v5 v2 (Services.some v0))))
  let assign : Body relations [U] :=
    exists7
      (Body.both
        (Body.equal v7
          (transitionExpr
            (runningExpr
              (statementControlExpr
                (Body.tag 22 (Services.pair v6 v5)) v2)
              v1 v0)
            Services.leaf
            (runningExpr (unitControlExpr v2) v3 v0)))
        (Body.both
          (Body.call evalSlot (Services.pack3 v5 v1 (Services.some v4)))
          (Body.call envUpdateSlot (Services.pack4 v1 v6 v4 v3))))
  let effect : Body relations [U] :=
    exists6
      (Body.both
        (Body.equal v6
          (transitionExpr
            (runningExpr
              (statementControlExpr
                (Body.tag 23 (Services.pair v4 v3)) v2)
              v1 v0)
            Services.leaf
            (runningExpr (statementControlExpr v3 v2) v1 v0)))
        (Body.call evalSlot (Services.pack3 v4 v1 (Services.some v5))))
  let ret : Body relations [U] :=
    exists5
      (Body.both
        (Body.equal v5
          (transitionExpr
            (runningExpr
              (statementControlExpr (Body.tag 24 v3) v2)
              v1 v0)
            Services.leaf
            (returnedExpr v4 v1 v0)))
        (Body.call evalSlot (Services.pack3 v3 v1 (Services.some v4))))
  let iteTrue : Body relations [U] :=
    exists6
      (Body.both
        (Body.equal v6
          (transitionExpr
            (runningExpr
              (statementControlExpr
                (Body.tag 25 <|
                  Services.pair v5 <|
                    Services.pair v4 v3) v2)
              v1 v0)
            Services.leaf
            (runningExpr (statementControlExpr v4 v2) v1 v0)))
        (Body.call evalSlot
          (Services.pack3 v5 v1
            (Services.some (Services.quote (valueCode (.bool true)))))))
  let iteFalse : Body relations [U] :=
    exists6
      (Body.both
        (Body.equal v6
          (transitionExpr
            (runningExpr
              (statementControlExpr
                (Body.tag 25 <|
                  Services.pair v5 <|
                    Services.pair v4 v3) v2)
              v1 v0)
            Services.leaf
            (runningExpr (statementControlExpr v3 v2) v1 v0)))
        (Body.call evalSlot
          (Services.pack3 v5 v1
            (Services.some (Services.quote (valueCode (.bool false)))))))
  let sequence : Body relations [U] :=
    exists5
      (Body.equal v5
        (transitionExpr
          (runningExpr
            (statementControlExpr
              (Body.tag 27 (Services.pair v4 v3)) v2)
            v1 v0)
          Services.leaf
          (runningExpr
            (statementControlExpr v4 (sequenceContExpr v3 v2)) v1 v0)))
  let whileTrue : Body relations [U] :=
    exists6
      (Body.both
        (Body.equal v6
          (transitionExpr
            (runningExpr
              (statementControlExpr
                (Body.tag 26 <|
                  Services.pair v5 <|
                    Services.pair v4 v3) v2)
              v1 v0)
            Services.leaf
            (runningExpr
              (statementControlExpr v4 (whileContExpr v5 v4 v3 v2)) v1 v0)))
        (Body.call evalSlot
          (Services.pack3 v5 v1
            (Services.some (Services.quote (valueCode (.bool true)))))))
  let whileFalse : Body relations [U] :=
    exists6
      (Body.both
        (Body.equal v6
          (transitionExpr
            (runningExpr
              (statementControlExpr
                (Body.tag 26 <|
                  Services.pair v5 <|
                    Services.pair v4 v3) v2)
              v1 v0)
            Services.leaf
            (runningExpr (statementControlExpr v3 v2) v1 v0)))
        (Body.call evalSlot
          (Services.pack3 v5 v1
            (Services.some (Services.quote (valueCode (.bool false)))))))
  let finishSequence : Body relations [U] :=
    exists4
      (Body.equal v4
        (transitionExpr
          (runningExpr (unitControlExpr (sequenceContExpr v3 v2)) v1 v0)
          Services.leaf
          (runningExpr (statementControlExpr v3 v2) v1 v0)))
  let finishWhile : Body relations [U] :=
    exists6
      (Body.equal v6
        (transitionExpr
          (runningExpr (unitControlExpr (whileContExpr v5 v4 v3 v2)) v1 v0)
          Services.leaf
          (runningExpr
            (statementControlExpr
              (Body.tag 26 (Services.pair v5 (Services.pair v4 v3))) v2)
            v1 v0)))
  let fallThrough : Body relations [U] :=
    exists2
      (Body.equal v2
        (transitionExpr
          (runningExpr (unitControlExpr Services.leaf) v0 v1)
          Services.leaf
          (failedExpr (Services.quote (stringCode "fell through")) v0 v1)))
  let leaveScope : Body relations [U] :=
    exists5
      (Body.equal v5
        (transitionExpr
          (runningExpr (unitControlExpr (Body.tag 102 v4))
            (Services.cons (Services.pair v3 v2) v1) v0)
          Services.leaf
          (runningExpr (unitControlExpr v4) v1 v0)))
  Body.either base <|
  Body.either bind <|
  Body.either localBind <|
  Body.either assign <|
  Body.either effect <|
  Body.either ret <|
  Body.either iteTrue <|
  Body.either iteFalse <|
  Body.either sequence <|
  Body.either whileTrue <|
  Body.either whileFalse <|
  Body.either finishSequence <|
  Body.either finishWhile <|
  Body.either fallThrough <|
  Body.either leaveScope <|
  Body.either bindRequest effectRequest

def machineEquation : {G : Scope} -> Slot machineSlots G ->
    Body relations G
  | _, .here => execBody
  | _, .there rest1 =>
      match rest1 with
      | .here => evalBody
      | .there rest2 =>
          match rest2 with
          | .here => envLookupBody
          | .there rest3 =>
              match rest3 with
              | .here => envUpdateBody
              | .there rest4 =>
                  match rest4 with
                  | .here => requestBody
                  | .there impossible => nomatch impossible

def equation : {G : Scope} -> Slot relations G -> Body relations G :=
  Slots.join
    (fun i => (ProgramLogic.program.body i).map (Slots.left machineSlots))
    machineEquation

def program : Api.Program relations := { body := equation }

/-- The full machine preserves every query of the checked initial fragment. -/
theorem preservesInitial :
    Api.Preserves ProgramLogic.program program
      (Slots.left machineSlots) := by
  intro K index
  change Slots.join
    (fun i => (ProgramLogic.program.body i).map
      (Slots.left machineSlots))
    machineEquation (Slots.left machineSlots index) =
      (ProgramLogic.program.body index).map
        (Slots.left machineSlots)
  exact Slots.joinLeft _ _ index

theorem program_requestSlot : program.body requestSlot = requestBody :=
  Slots.joinRight (X := Body relations)
    (fun i => (ProgramLogic.program.body i).map (Slots.left machineSlots))
    machineEquation (.there (.there (.there (.there .here))))

theorem program_execSlot :
    program.body execSlot = execBody := by
  change Slots.join
    (fun i => (ProgramLogic.program.body i).map
      (Slots.left machineSlots))
    machineEquation (Slots.right ProgramLogic.relations .here) = _
  exact Slots.joinRight _ _ .here

theorem initial_forward {input : Data}
    (run : Api.Holds ProgramLogic.program ProgramLogic.controlSlot input) :
    Api.Holds program execSlot input := by
  unfold Api.Holds at run
  unfold Api.Holds
  rw [program_execSlot]
  apply Api.Run.left
  apply Api.Run.call
  exact Api.Run.map preservesInitial run

theorem program_evalSlot :
    program.body evalSlot = evalBody := by
  change Slots.join
    (fun i => (ProgramLogic.program.body i).map
      (Slots.left machineSlots))
    machineEquation (Slots.right ProgramLogic.relations (.there .here)) = _
  exact Slots.joinRight _ _ (.there .here)

theorem program_envLookupSlot :
    program.body envLookupSlot = envLookupBody := by
  change Slots.join
    (fun i => (ProgramLogic.program.body i).map
      (Slots.left machineSlots))
    machineEquation
      (Slots.right ProgramLogic.relations (.there (.there .here))) = _
  exact Slots.joinRight _ _ (.there (.there .here))

theorem program_envUpdateSlot :
    program.body envUpdateSlot = envUpdateBody := by
  change Slots.join
    (fun i => (ProgramLogic.program.body i).map
      (Slots.left machineSlots))
    machineEquation
      (Slots.right ProgramLogic.relations (.there (.there (.there .here)))) = _
  exact Slots.joinRight _ _ (.there (.there (.there .here)))

theorem sequence_forward (first second : RStmt) (continuation env : Data)
    (state : ApiState) :
    Api.Holds program execSlot (transitionCode
      (runningCode (statementControl (.seq first second) continuation) env state)
      noEvent
      (runningCode
        (statementControl first (sequenceCont second continuation)) env state)) := by
  unfold Api.Holds
  rw [program_execSlot]
  iterate 8 apply Api.Run.right
  apply Api.Run.left
  apply Api.Run.witness (rStmtCode first)
  apply Api.Run.witness (rStmtCode second)
  apply Api.Run.witness continuation
  apply Api.Run.witness env
  apply Api.Run.witness (ApiCode.state state)
  apply Api.Run.equal
  simp [Api.bind, Api.single, Api.Expr.get, Api.Expr.getLit,
    v0, v1, v2, v3, v4, v5,
    runningExpr, transitionExpr, statementControlExpr, sequenceContExpr,
    statementControl, sequenceCont, runningCode, runningCodeRaw,
    runningOutcome,
    Body.tag, Services.tagTerm, taggedCode, tagCode,
    Services.quote,
    ApiCode.state, rStmtCode, noEvent, transitionCode, Services.pack3,
    Services.pack4, Services.pair, Services.fork, Services.leaf]

theorem envLookup_head_forward (key value tail : Data) :
    Api.Holds program envLookupSlot
      (pack3Data (consData (pairData key value) tail) .leaf value) := by
  unfold Api.Holds
  rw [program_envLookupSlot]
  apply Api.Run.left
  apply Api.Run.witness (consData (pairData key value) tail)
  apply Api.Run.witness (Data.leaf)
  apply Api.Run.witness key
  apply Api.Run.witness tail
  apply Api.Run.witness value
  apply Api.Run.both
  . apply Api.Run.equal
    rfl
  . apply Api.Run.both
    . apply Api.Run.equal
      rfl
    . apply Api.Run.equal
      rfl

theorem envLookup_tail_forward (key headValue tail index value : Data)
    (rest : Api.Holds program envLookupSlot
      (pack3Data tail index value)) :
    Api.Holds program envLookupSlot
      (pack3Data
        (consData (pairData key headValue) tail)
        (.fork .leaf index) value) := by
  unfold Api.Holds at rest
  unfold Api.Holds
  rw [program_envLookupSlot]
  apply Api.Run.right
  apply Api.Run.witness (consData (pairData key headValue) tail)
  apply Api.Run.witness (.fork .leaf index)
  apply Api.Run.witness index
  apply Api.Run.witness key
  apply Api.Run.witness headValue
  apply Api.Run.witness tail
  apply Api.Run.witness value
  apply Api.Run.both
  . apply Api.Run.equal
    rfl
  . apply Api.Run.both
    . apply Api.Run.equal
      rfl
    . apply Api.Run.both
      . apply Api.Run.equal
        rfl
      . apply Api.Run.call
        simpa [Api.bind, Api.single, Api.Expr.get, Api.Expr.getLit,
          v0, v1, v2, v3, v4, v5, v6, v7, Services.quote,
          Services.pack3, Services.pair, Services.cons,
          Services.fork, Services.leaf, pack3Data] using rest

theorem eval_unit_forward (env : Data) :
    Api.Holds program evalSlot
      (pack3Data (rExprCode .unit) env
        (someValue (valueCode .unit))) := by
  unfold Api.Holds
  rw [program_evalSlot]
  apply Api.Run.right
  apply Api.Run.left
  apply Api.Run.witness env
  apply Api.Run.equal
  simp [rExprCode, valueCode, taggedCode, tagCode, Services.pack3,
    someValue, Services.quote, Services.pair, Services.fork,
    Api.bind, Api.single, Api.Expr.get, Api.Expr.getLit, v0, v1]
  rfl

theorem eval_null_forward (env : Data) :
    Api.Holds program evalSlot
      (pack3Data (rExprCode .null) env
        (someValue (valueCode (.ptr Ptr.null)))) := by
  unfold Api.Holds
  rw [program_evalSlot]
  iterate 4 apply Api.Run.right
  apply Api.Run.left
  apply Api.Run.witness env
  apply Api.Run.equal
  simp [rExprCode, valueCode, ApiCode.ptr, taggedCode, tagCode,
    Services.pack3, someValue, Services.quote, Services.pair,
    Services.fork, pack3Data, Api.bind, Api.single,
    Api.Expr.get, Api.Expr.getLit, v0, v1]
  rfl

theorem eval_variable_forward (index env value : Data)
    (lookup : Api.Holds program envLookupSlot
      (pack3Data env index value)) :
    Api.Holds program evalSlot
      (pack3Data (taggedCode 0 index) env (someValue value)) := by
  unfold Api.Holds at lookup
  unfold Api.Holds
  rw [program_evalSlot]
  apply Api.Run.left
  apply Api.Run.witness index
  apply Api.Run.witness env
  apply Api.Run.witness value
  apply Api.Run.both
  . apply Api.Run.equal
    simp [Body.tag, Services.tagTerm, taggedCode, tagCode,
      Services.pack3, someValue, Services.quote, Services.pair,
      Services.fork, pack3Data, Api.bind, Api.single,
      Api.Expr.get, Api.Expr.getLit, v0, v1, v2, v3]
    rfl
  . apply Api.Run.call
    simpa [Api.bind, Api.single, Api.Expr.get, Api.Expr.getLit,
      v0, v1, v2, v3, someValue, Services.pack3, Services.quote,
      Services.pair, Services.fork, Services.leaf, pack3Data]
      using lookup

theorem bind_variable_forward (name : String) (index : Nat) (body : RStmt)
    (continuation env value : Data) (state : ApiState)
    (lookup : Api.Holds program envLookupSlot
      (pack3Data env (natCode index) value)) :
    Api.Holds program execSlot (transitionCode
      (runningCode
        (statementControl (.bind name (.var index) body) continuation)
        env state)
      noEvent
      (runningCode (statementControl body (scopeCont continuation))
        (envBind (stringCode name) value env) state)) := by
  have evaluated := eval_variable_forward (natCode index) env value lookup
  unfold Api.Holds
  rw [program_execSlot]
  apply Api.Run.right
  apply Api.Run.left
  apply Api.Run.witness (stringCode name)
  apply Api.Run.witness (rExprCode (.var index))
  apply Api.Run.witness (rStmtCode body)
  apply Api.Run.witness continuation
  apply Api.Run.witness env
  apply Api.Run.witness (ApiCode.state state)
  apply Api.Run.witness value
  apply Api.Run.both
  . apply Api.Run.equal
    simp [runningExpr, transitionExpr, statementControlExpr,
      Body.tag, Services.tagTerm, taggedCode, tagCode,
      Services.pack3, Services.pack4, Services.pair, Services.fork,
      Services.leaf, Services.quote, Api.bind, Api.single,
      Api.Expr.get, Api.Expr.getLit, v0, v1, v2, v3, v4, v5, v6, v7,
      rExprCode, rStmtCode, statementControl, scopeCont, envBind,
      runningCode, runningCodeRaw, runningOutcome, noEvent,
      transitionCode, ApiCode.state]
    rfl
  . apply Api.Run.call
    exact evaluated

theorem bind_null_forward (name : String) (body : RStmt)
    (continuation env : Data) (state : ApiState) :
    Api.Holds program execSlot (transitionCode
      (runningCode
        (statementControl (.bind name .null body) continuation)
        env state)
      noEvent
      (runningCode (statementControl body (scopeCont continuation))
        (envBind (stringCode name) (valueCode (.ptr Ptr.null)) env) state)) := by
  have evaluated := eval_null_forward env
  unfold Api.Holds
  rw [program_execSlot]
  apply Api.Run.right
  apply Api.Run.left
  apply Api.Run.witness (stringCode name)
  apply Api.Run.witness (rExprCode .null)
  apply Api.Run.witness (rStmtCode body)
  apply Api.Run.witness continuation
  apply Api.Run.witness env
  apply Api.Run.witness (ApiCode.state state)
  apply Api.Run.witness (valueCode (.ptr Ptr.null))
  apply Api.Run.both
  . apply Api.Run.equal
    rfl
  . apply Api.Run.call
    exact evaluated

theorem local_null_forward (name : String) (body : RStmt)
    (continuation env : Data) (state : ApiState) :
    Api.Holds program execSlot (transitionCode
      (runningCode
        (statementControl (.local name .ptr .null body) continuation)
        env state)
      noEvent
      (runningCode (statementControl body (scopeCont continuation))
        (envBind (stringCode name) (valueCode (.ptr Ptr.null)) env) state)) := by
  have evaluated := eval_null_forward env
  unfold Api.Holds
  rw [program_execSlot]
  apply Api.Run.right
  apply Api.Run.right
  apply Api.Run.left
  apply Api.Run.witness (stringCode name)
  apply Api.Run.witness (natCode (tyTag .ptr))
  apply Api.Run.witness (rExprCode .null)
  apply Api.Run.witness (rStmtCode body)
  apply Api.Run.witness continuation
  apply Api.Run.witness env
  apply Api.Run.witness (ApiCode.state state)
  apply Api.Run.witness (valueCode (.ptr Ptr.null))
  apply Api.Run.both
  . apply Api.Run.equal
    simp [runningExpr, transitionExpr, statementControlExpr,
      Body.tag, Services.tagTerm, taggedCode, tagCode,
      Services.pack3, Services.pack4, Services.pair, Services.fork,
      Services.leaf, Services.quote, Api.bind, Api.single,
      Api.Expr.get, Api.Expr.getLit, v0, v1, v2, v3, v4, v5, v6, v7, v8,
      rExprCode, rStmtCode, statementControl, scopeCont, envBind,
      runningCode, runningCodeRaw, runningOutcome, noEvent,
      transitionCode, ApiCode.state, tyTag]
    rfl
  . apply Api.Run.call
    exact evaluated

theorem envUpdate_head_forward (key oldValue tail newValue : Data) :
    Api.Holds program envUpdateSlot
      (pack4Data
        (consData (pairData key oldValue) tail)
        .leaf
        newValue
        (consData (pairData key newValue) tail)) := by
  unfold Api.Holds
  rw [program_envUpdateSlot]
  apply Api.Run.left
  apply Api.Run.witness (consData (pairData key oldValue) tail)
  apply Api.Run.witness (Data.leaf)
  apply Api.Run.witness newValue
  apply Api.Run.witness (consData (pairData key newValue) tail)
  apply Api.Run.witness key
  apply Api.Run.witness oldValue
  apply Api.Run.witness tail
  apply Api.Run.both
  . apply Api.Run.equal
    rfl
  . apply Api.Run.both
    . apply Api.Run.equal
      rfl
    . apply Api.Run.both
      . apply Api.Run.equal
        rfl
      . apply Api.Run.equal
        rfl

theorem eval_true_holds (env : Data) :
    Api.Holds program evalSlot
      (pack3Data (rExprCode (.boolLit true)) env
        (someValue (valueCode (.bool true)))) := by
  unfold Api.Holds
  rw [program_evalSlot]
  apply Api.Run.right
  apply Api.Run.right
  apply Api.Run.left
  apply Api.Run.witness env
  apply Api.Run.equal
  simp [rExprCode, valueCode, taggedCode, tagCode, Services.pack3,
    someValue, Services.quote, Services.pair, Services.fork,
    pack3Data, Api.bind, Api.single, Api.Expr.get, Api.Expr.getLit,
    v0, v1]
  rfl

theorem eval_false_holds (env : Data) :
    Api.Holds program evalSlot
      (pack3Data (rExprCode (.boolLit false)) env
        (someValue (valueCode (.bool false)))) := by
  unfold Api.Holds
  rw [program_evalSlot]
  iterate 3 apply Api.Run.right
  apply Api.Run.left
  apply Api.Run.witness env
  apply Api.Run.equal
  simp [rExprCode, valueCode, taggedCode, tagCode, Services.pack3,
    someValue, Services.quote, Services.pair, Services.fork,
    pack3Data, Api.bind, Api.single, Api.Expr.get, Api.Expr.getLit,
    v0, v1]
  rfl

theorem effect_forward (expression : RExpr) (value : Data) (body : RStmt)
    (continuation env : Data) (state : ApiState)
    (evaluated : Api.Holds program evalSlot
      (pack3Data (rExprCode expression) env (someValue value))) :
    Api.Holds program execSlot (transitionCode
      (runningCode
        (statementControl (.effect expression body) continuation)
        env state)
      noEvent
      (runningCode (statementControl body continuation) env state)) := by
  unfold Api.Holds
  rw [program_execSlot]
  iterate 4 apply Api.Run.right
  apply Api.Run.left
  apply Api.Run.witness value
  apply Api.Run.witness (rExprCode expression)
  apply Api.Run.witness (rStmtCode body)
  apply Api.Run.witness continuation
  apply Api.Run.witness env
  apply Api.Run.witness (ApiCode.state state)
  apply Api.Run.both
  . apply Api.Run.equal
    rfl
  . apply Api.Run.call
    exact evaluated

theorem return_forward (expression : RExpr) (value continuation env : Data)
    (state : ApiState)
    (evaluated : Api.Holds program evalSlot
      (pack3Data (rExprCode expression) env (someValue value))) :
    Api.Holds program execSlot (transitionCode
      (runningCode
        (statementControl (.return expression) continuation) env state)
      noEvent
      (returnedCode value env state)) := by
  unfold Api.Holds
  rw [program_execSlot]
  iterate 5 apply Api.Run.right
  apply Api.Run.left
  apply Api.Run.witness value
  apply Api.Run.witness (rExprCode expression)
  apply Api.Run.witness continuation
  apply Api.Run.witness env
  apply Api.Run.witness (ApiCode.state state)
  apply Api.Run.both
  . apply Api.Run.equal
    rfl
  . apply Api.Run.call
    exact evaluated

theorem ite_true_forward (thenBranch elseBranch : RStmt)
    (continuation env : Data) (state : ApiState) :
    Api.Holds program execSlot (transitionCode
      (runningCode
        (statementControl (.ite (.boolLit true) thenBranch elseBranch) continuation)
        env state)
      noEvent
      (runningCode (statementControl thenBranch continuation) env state)) := by
  have evaluated := eval_true_holds env
  unfold Api.Holds
  rw [program_execSlot]
  iterate 6 apply Api.Run.right
  apply Api.Run.left
  apply Api.Run.witness (rExprCode (.boolLit true))
  apply Api.Run.witness (rStmtCode thenBranch)
  apply Api.Run.witness (rStmtCode elseBranch)
  apply Api.Run.witness continuation
  apply Api.Run.witness env
  apply Api.Run.witness (ApiCode.state state)
  apply Api.Run.both
  . apply Api.Run.equal
    rfl
  . apply Api.Run.call
    exact evaluated

theorem ite_false_forward (thenBranch elseBranch : RStmt)
    (continuation env : Data) (state : ApiState) :
    Api.Holds program execSlot (transitionCode
      (runningCode
        (statementControl (.ite (.boolLit false) thenBranch elseBranch) continuation)
        env state)
      noEvent
      (runningCode (statementControl elseBranch continuation) env state)) := by
  have evaluated := eval_false_holds env
  unfold Api.Holds
  rw [program_execSlot]
  iterate 7 apply Api.Run.right
  apply Api.Run.left
  apply Api.Run.witness (rExprCode (.boolLit false))
  apply Api.Run.witness (rStmtCode thenBranch)
  apply Api.Run.witness (rStmtCode elseBranch)
  apply Api.Run.witness continuation
  apply Api.Run.witness env
  apply Api.Run.witness (ApiCode.state state)
  apply Api.Run.both
  . apply Api.Run.equal
    rfl
  . apply Api.Run.call
    exact evaluated

theorem while_true_forward (body afterBranch : RStmt)
    (continuation env : Data) (state : ApiState) :
    Api.Holds program execSlot (transitionCode
      (runningCode
        (statementControl
          (.whileDo (.boolLit true) body afterBranch) continuation)
        env state)
      noEvent
      (runningCode
        (statementControl body
          (whileCont (.boolLit true) body afterBranch continuation))
        env state)) := by
  have evaluated := eval_true_holds env
  unfold Api.Holds
  rw [program_execSlot]
  iterate 9 apply Api.Run.right
  apply Api.Run.left
  apply Api.Run.witness (rExprCode (.boolLit true))
  apply Api.Run.witness (rStmtCode body)
  apply Api.Run.witness (rStmtCode afterBranch)
  apply Api.Run.witness continuation
  apply Api.Run.witness env
  apply Api.Run.witness (ApiCode.state state)
  apply Api.Run.both
  . apply Api.Run.equal
    simp [runningExpr, transitionExpr, statementControlExpr, whileContExpr,
      Body.tag, Services.tagTerm, taggedCode, tagCode,
      Services.pack3, Services.pack4, Services.pair, Services.fork,
      Services.leaf, Services.quote, Api.bind, Api.single,
      Api.Expr.get, Api.Expr.getLit, v0, v1, v2, v3, v4, v5, v6,
      rExprCode, rStmtCode, statementControl, whileCont,
      runningCode, runningCodeRaw, runningOutcome, noEvent,
      transitionCode, ApiCode.state]
  . apply Api.Run.call
    exact evaluated

theorem while_false_forward (body afterBranch : RStmt)
    (continuation env : Data) (state : ApiState) :
    Api.Holds program execSlot (transitionCode
      (runningCode
        (statementControl
          (.whileDo (.boolLit false) body afterBranch) continuation)
        env state)
      noEvent
      (runningCode (statementControl afterBranch continuation) env state)) := by
  have evaluated := eval_false_holds env
  unfold Api.Holds
  rw [program_execSlot]
  iterate 10 apply Api.Run.right
  apply Api.Run.left
  apply Api.Run.witness (rExprCode (.boolLit false))
  apply Api.Run.witness (rStmtCode body)
  apply Api.Run.witness (rStmtCode afterBranch)
  apply Api.Run.witness continuation
  apply Api.Run.witness env
  apply Api.Run.witness (ApiCode.state state)
  apply Api.Run.both
  . apply Api.Run.equal
    rfl
  . apply Api.Run.call
    exact evaluated

theorem assign_variable_forward (target source : Nat) (continuation env value newEnv : Data)
    (state : ApiState)
    (lookup : Api.Holds program envLookupSlot
      (pack3Data env (natCode source) value))
    (update : Api.Holds program envUpdateSlot
      (pack4Data env (natCode target) value newEnv)) :
    Api.Holds program execSlot (transitionCode
      (runningCode
        (statementControl (.assign target (.var source)) continuation)
        env state)
      noEvent
      (runningCode (unitControl continuation) newEnv state)) := by
  have evaluated := eval_variable_forward (natCode source) env value lookup
  unfold Api.Holds
  rw [program_execSlot]
  iterate 3 apply Api.Run.right
  apply Api.Run.left
  apply Api.Run.witness (natCode target)
  apply Api.Run.witness (rExprCode (.var source))
  apply Api.Run.witness value
  apply Api.Run.witness newEnv
  apply Api.Run.witness continuation
  apply Api.Run.witness env
  apply Api.Run.witness (ApiCode.state state)
  apply Api.Run.both
  . apply Api.Run.equal
    simp [runningExpr, transitionExpr, statementControlExpr, unitControlExpr,
      Body.tag, Services.tagTerm, taggedCode, tagCode,
      Services.pack3, Services.pack4, Services.pair, Services.fork,
      Services.leaf, Services.quote, Api.bind, Api.single,
      Api.Expr.get, Api.Expr.getLit, v0, v1, v2, v3, v5, v6, v7,
      rExprCode, rStmtCode, statementControl, runningCode, runningCodeRaw,
      runningOutcome, noEvent, transitionCode, ApiCode.state]
    rfl
  . apply Api.Run.both
    . apply Api.Run.call
      exact evaluated
    . apply Api.Run.call
      exact update

end Gnosis.Language.ProgramMachine
