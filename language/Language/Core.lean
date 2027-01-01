/-! A minimal typed imperative core shared by interpretation and compilation.

The language's type system is independent of the verification conditions.  The
first fragment is deliberately small: functions, typed locals, conditionals,
loops, integer and pointer operations, and calls to declared runtime
operations.  Programs are checked before any executable component consumes
them. -/

namespace Gnosis.Language

inductive Ty where
  | unit
  | bool
  | i32
  | i64
  | u32
  | ptr
  | draw
  | bytes
  deriving Repr, DecidableEq

def Ty.toString : Ty -> String
  | .unit => "unit"
  | .bool => "bool"
  | .i32 => "i32"
  | .i64 => "i64"
  | .u32 => "u32"
  | .ptr => "ptr"
  | .draw => "draw"
  | .bytes => "bytes"

instance : ToString Ty where
  toString := Ty.toString

inductive UnOp where
  | i32LtZero
  | i32GeZero
  | i32EqZero
  | i32SgtZero
  | i32ToI64
  | i64Neg
  | i64SltZero
  | i64SgtZero
  | ptrIsNull
  | boolNot
  deriving Repr, DecidableEq

inductive BinOp where
  | u32Sub
  | u32Eq
  | i32Add
  | i32Sub
  | i64Add
  | i64Sub
  | i64Ule
  | i64Eq
  deriving Repr, DecidableEq

/-- Typed operations of the byte allocator. Sizes are unsigned bit
patterns in an i64 operand. Octet literals carry their arity. -/
inductive MemoryOp where
  | malloc | calloc | realloc | free | offset
  | store32 | store64 | load32 | load64 | writeBytes | readBytes
  | octets (count : Nat)
  deriving Repr, DecidableEq

namespace MemoryOp

def operations : List MemoryOp :=
  [.malloc,.calloc,.realloc,.free,.offset,.store32,.store64,.load32,.load64,.writeBytes,.readBytes]

def name : MemoryOp -> String
  | .malloc => "malloc"
  | .calloc => "calloc"
  | .realloc => "realloc"
  | .free => "free"
  | .offset => "offset"
  | .store32 => "store32"
  | .store64 => "store64"
  | .load32 => "load32"
  | .load64 => "load64"
  | .writeBytes => "writeBytes"
  | .readBytes => "readBytes"
  | .octets _ => "octets"

def args : MemoryOp -> List Ty
  | .malloc => [.i64]
  | .calloc => [.i64,.i64]
  | .realloc | .offset | .readBytes | .store64 => [.ptr,.i64]
  | .free | .load32 | .load64 => [.ptr]
  | .store32 => [.ptr,.i32]
  | .writeBytes => [.ptr,.bytes]
  | .octets n => List.replicate n .i32

def result : MemoryOp -> Ty
  | .malloc | .calloc | .realloc | .offset => .ptr
  | .load32 => .i32
  | .load64 => .i64
  | .readBytes | .octets _ => .bytes
  | .free | .store32 | .store64 | .writeBytes => .unit

end MemoryOp

inductive Builtin where
  | rngOpen
  | rngDraw
  | drawIsOk
  | drawValue
  | rngClose
  | allocNode
  | releaseNode
  | loadValue
  | storeValue
  | loadNext
  | storeNext
  | decimal
  | bytesLength
  | bytesDrop
  | stdoutWrite
  | memory (op : MemoryOp)
  deriving Repr, DecidableEq

/-- Synchronous buffer and descriptor calls. Source programs select
from fixed signatures and cannot supply arbitrary foreign symbols. -/
inductive StreamOp where
  | newBuffer | freeBuffer | openInput | read | write | close | report
  | bufferByte | argByte | putByte | putInt | selectInputs
  deriving Repr, DecidableEq

structure StreamSignature where
  name : String
  symbol : String
  args : List Ty
  result : Ty

def StreamOp.signature : StreamOp -> StreamSignature
  | .newBuffer => .mk "bufferNew" "gnosis_buffer_new" [.i64] .i64
  | .freeBuffer => .mk "bufferFree" "gnosis_buffer_free" [.i64] .unit
  | .openInput => .mk "openInputArg" "gnosis_open_input_arg" [.i32] .i32
  | .read => .mk "streamRead" "gnosis_stream_read" [.i32, .i64, .i64] .i64
  | .write => .mk "streamWrite" "gnosis_stream_write" [.i32, .i64, .i64, .i64] .i64
  | .close => .mk "streamClose" "gnosis_stream_close" [.i32] .i32
  | .report => .mk "reportError" "gnosis_report_error" [.i32] .unit
  | .bufferByte => .mk "bufferByte" "gnosis_buffer_byte" [.i64, .i64] .i64
  | .argByte => .mk "argByte" "gnosis_arg_byte" [.i32, .i64] .i64
  | .putByte => .mk "streamPutByte" "gnosis_stream_put_byte" [.i32, .i64] .i32
  | .selectInputs => .mk "selectInputs" "gnosis_select_inputs" [.i32] .i32
  | .putInt => .mk "streamPutInt" "gnosis_stream_put_int" [.i32, .i64] .i32

def StreamOp.all : List StreamOp :=
  [.newBuffer, .freeBuffer, .openInput, .read, .write, .close, .report, .bufferByte, .argByte, .putByte, .putInt, .selectInputs]

inductive Expr where
  | var (name : String)
  | unit
  | boolLit (value : Bool)
  | i32Lit (value : Int32)
  | i64Lit (value : Int64)
  | u32Lit (value : UInt32)
  | null
  | unary (op : UnOp) (arg : Expr)
  | binary (op : BinOp) (left right : Expr)
  | builtin (op : Builtin) (args : List Expr)
  | stream (op : StreamOp) (args : List Expr)
  deriving Repr

/-- Calls have type i32 -> i32 or i64 -> i64 -> i32. A unary
call uses the literal unit in the unused expression slot. The callee
gets exactly the declared formals in a fresh environment. -/
structure Target where
  name : String
  first : String
  second : Option String
  deriving DecidableEq, Repr

def Target.params (t : Target) : List (Prod String Ty) :=
  match t.second with
  | none => [(t.first, .i32)]
  | some y => [(t.first, .i64), (y, .i64)]

inductive Stmt where
  | bind (name : String) (value : Expr) (body : Stmt)
  | local (name : String) (ty : Ty) (initial : Expr) (body : Stmt)
  | assign (name : String) (value : Expr)
  | effect (value : Expr) (body : Stmt)
  | discard (value : Expr)
  | return (value : Expr)
  | ite (condition : Expr) (thenBranch elseBranch : Stmt)
  | whileDo (condition : Expr) (body after : Stmt)
  | seq (first second : Stmt)
  | invoke (t : Target) (a b : Expr) (x : String) (callee next : Stmt)
  | unresolved
  deriving Repr

structure Function where
  name : String
  params : List (Prod String Ty)
  result : Ty
  body : Stmt
  deriving Repr

structure Program where
  entry : String
  functions : List Function
  moduleName : String := ""
  deriving Repr

mutual
private def exprEq (x y : Expr) : Decidable (x = y) := by
  cases x <;> cases y <;> try exact .isFalse (by intro eq; contradiction)
  all_goals try exact .isTrue rfl
  all_goals simp only [Expr.unary.injEq, Expr.binary.injEq, Expr.builtin.injEq,
    Expr.stream.injEq, Expr.var.injEq, Expr.i32Lit.injEq, Expr.i64Lit.injEq,
    Expr.u32Lit.injEq, Expr.boolLit.injEq]
  all_goals try infer_instance
  case unary.unary =>
    rename_i _ a _ b
    letI := exprEq a b
    infer_instance
  case binary.binary =>
    rename_i _ a b _ c d
    letI := exprEq a c
    letI := exprEq b d
    infer_instance
  all_goals
    rename_i _ xs _ ys
    letI := exprsEq xs ys
    infer_instance
private def exprsEq : (xs ys : List Expr) -> Decidable (xs = ys)
  | [], [] => .isTrue rfl
  | [], _ :: _ | _ :: _, [] => .isFalse (by intro eq; contradiction)
  | x :: xs, y :: ys => by
    letI := exprEq x y
    letI := exprsEq xs ys
    simp only [List.cons.injEq]
    infer_instance
end

instance : DecidableEq Expr := exprEq
deriving instance DecidableEq for Stmt
deriving instance DecidableEq for Function
deriving instance DecidableEq for Program

def Stmt.guaranteedReturn : Stmt -> Bool
  | .return _ => true
  | .assign _ _ => false
  | .bind _ _ body => body.guaranteedReturn
  | .local _ _ _ body => body.guaranteedReturn
  | .effect _ body => body.guaranteedReturn
  | .discard _ => false
  | .ite _ thenBranch elseBranch =>
      thenBranch.guaranteedReturn && elseBranch.guaranteedReturn
  | .whileDo _ _ after => after.guaranteedReturn
  | .seq first second => first.guaranteedReturn || second.guaranteedReturn
  | .invoke _ _ _ _ _ next => next.guaranteedReturn
  | .unresolved => false

namespace Builtin

def argTypes : Builtin -> List Ty
  | .rngOpen => []
  | .rngDraw => [.i32]
  | .drawIsOk => [.draw]
  | .drawValue => [.draw]
  | .rngClose => [.i32]
  | .allocNode => []
  | .releaseNode => [.ptr]
  | .loadValue => [.ptr]
  | .storeValue => [.ptr, .i32]
  | .loadNext => [.ptr]
  | .storeNext => [.ptr, .ptr]
  | .decimal => [.i64]
  | .bytesLength => [.bytes]
  | .bytesDrop => [.bytes, .i64]
  | .stdoutWrite => [.bytes]
  | .memory op => op.args

def resultType : Builtin -> Ty
  | .rngOpen => .i32
  | .rngDraw => .draw
  | .drawIsOk => .bool
  | .drawValue => .i32
  | .rngClose => .i32
  | .allocNode => .ptr
  | .releaseNode => .unit
  | .loadValue => .i32
  | .storeValue => .unit
  | .loadNext => .ptr
  | .storeNext => .unit
  | .decimal => .bytes
  | .bytesLength => .i64
  | .bytesDrop => .bytes
  | .stdoutWrite => .i64
  | .memory op => op.result

end Builtin

namespace UnOp

def argType : UnOp -> Ty
  | .i32LtZero | .i32GeZero | .i32EqZero | .i32SgtZero => .i32
  | .i32ToI64 => .i32
  | .i64Neg => .i64
  | .i64SltZero | .i64SgtZero => .i64
  | .ptrIsNull => .ptr
  | .boolNot => .bool

def resultType : UnOp -> Ty
  | .i32LtZero | .i32GeZero | .i32EqZero | .i32SgtZero => .bool
  | .i32ToI64 => .i64
  | .i64Neg => .i64
  | .i64SltZero | .i64SgtZero => .bool
  | .ptrIsNull => .bool
  | .boolNot => .bool

end UnOp

namespace BinOp

def argType : BinOp -> Ty
  | .u32Sub | .u32Eq => .u32
  | .i32Add | .i32Sub => .i32
  | .i64Add | .i64Sub | .i64Ule | .i64Eq => .i64

def resultType : BinOp -> Ty
  | .u32Sub => .u32
  | .i32Add | .i32Sub => .i32
  | .i64Add | .i64Sub => .i64
  | .u32Eq | .i64Ule | .i64Eq => .bool

def secondType (op : BinOp) : Ty := argType op

end BinOp

def lookupType (context : List (Prod String Ty)) (name : String) : Option Ty :=
  (context.find? (fun entry => entry.1 == name)).map (fun entry => entry.2)

def lookupFunction (program : Program) (name : String) : Option Function :=
  program.functions.find? (fun fn => fn.name == name)

def duplicateName (names : List String) : Bool :=
  match names with
  | [] => false
  | name :: rest => rest.contains name || duplicateName rest

structure CheckedExpr where
  ty : Ty

mutual

def checkExpr (program : Program) (context : List (Prod String Ty)) :
    Expr -> Except String CheckedExpr
  | .var name =>
      match lookupType context name with
      | some ty => .ok { ty := ty }
      | none => .error s!"unbound variable {name}"
  | .unit => .ok { ty := .unit }
  | .boolLit _ => .ok { ty := .bool }
  | .i32Lit _ => .ok { ty := .i32 }
  | .i64Lit _ => .ok { ty := .i64 }
  | .u32Lit _ => .ok { ty := .u32 }
  | .null => .ok { ty := .ptr }
  | .unary op arg => do
      let checked <- checkExpr program context arg
      if checked.ty = UnOp.argType op then
        .ok { ty := UnOp.resultType op }
      else
        .error s!"unary operation argument has type {checked.ty}"
  | .binary op left right => do
      let checkedLeft <- checkExpr program context left
      let checkedRight <- checkExpr program context right
      if checkedLeft.ty = BinOp.argType op &&
          checkedRight.ty = BinOp.secondType op then
        .ok { ty := BinOp.resultType op }
      else
        .error s!"binary operation argument types disagree"
  | .builtin op args => do
      checkArguments program context (Builtin.argTypes op) args
      .ok { ty := Builtin.resultType op }
  | .stream op args => do
      checkArguments program context op.signature.args args
      .ok { ty := op.signature.result }

def checkArguments (program : Program) (context : List (Prod String Ty)) :
    List Ty -> List Expr -> Except String Unit
  | [], [] => .ok ()
  | expected :: expectedRest, arg :: argRest => do
      let checked <- checkExpr program context arg
      if checked.ty = expected then
        checkArguments program context expectedRest argRest
      else
        .error s!"argument has type {checked.ty}, expected {expected}"
  | expected :: _, [] => .error s!"missing argument of type {expected}"
  | [], _ :: _ => .error "too many arguments"

def checkStmt (program : Program) (result : Ty)
    (context : List (Prod String Ty)) : Stmt -> Except String Unit
  | .bind name value body => do
      if context.any (fun entry => entry.1 == name) then
        .error s!"name {name} is already declared"
      let checked <- checkExpr program context value
      checkStmt program result ((name, checked.ty) :: context) body
  | .local name ty initial body => do
      if context.any (fun entry => entry.1 == name) then
        .error s!"name {name} is already declared"
      let checked <- checkExpr program context initial
      if checked.ty = ty then
        checkStmt program result ((name, ty) :: context) body
      else
        .error s!"initializer for {name} has type {checked.ty}, expected {ty}"
  | .assign name value => do
      match lookupType context name with
      | none => .error s!"assignment to undeclared variable {name}"
      | some expected =>
          let checked <- checkExpr program context value
          if checked.ty = expected then .ok ()
          else .error s!"assignment to {name} has type {checked.ty}, expected {expected}"
  | .effect value body => do
      discard <| checkExpr program context value
      checkStmt program result context body
  | .discard value => do
      discard <| checkExpr program context value
  | .return value => do
      let checked <- checkExpr program context value
      if checked.ty = result then .ok ()
      else .error s!"return has type {checked.ty}, expected {result}"
  | .ite condition thenBranch elseBranch => do
      let checked <- checkExpr program context condition
      if checked.ty != .bool then
        .error s!"condition has type {checked.ty}, expected bool"
      checkStmt program result context thenBranch
      checkStmt program result context elseBranch
  | .whileDo condition body after => do
      let checked <- checkExpr program context condition
      if checked.ty != .bool then
        .error s!"loop condition has type {checked.ty}, expected bool"
      checkStmt program result context body
      checkStmt program result context after
  | .unresolved => .error "unresolved import"
  | .invoke t a b x callee next => do
      if context.any (fun entry => entry.1 == x) then
        throw s!"name {x} is already declared"
      if lookupFunction program t.name != some (.mk t.name t.params .i32 callee) then
        throw s!"missing or inconsistent definition of {t.name}"
      match t.second with
      | none =>
        if b != .unit then throw "unexpected second argument in unary call"
        checkArguments program context [.i32] [a]
      | some _ => checkArguments program context [.i64, .i64] [a,b]
      checkStmt program result ((x, .i32) :: context) next
  | .seq first second => do
      checkStmt program result context first
      checkStmt program result context second

end

def checkFunction (program : Program) (fn : Function) : Except String Unit := do
  if duplicateName (fn.params.map (fun parameter => parameter.1)) then
    .error s!"duplicate parameter in {fn.name}"
  checkStmt program fn.result fn.params fn.body
  if !fn.body.guaranteedReturn then
    .error s!"function {fn.name} can fall through without returning"

def checkProgram (program : Program) : Except String Unit := do
  if duplicateName (program.functions.map (fun fn => fn.name)) then
    .error "duplicate function name"
  if lookupFunction program program.entry |>.isNone then
    .error s!"entry function {program.entry} is missing"
  for fn in program.functions do
    checkFunction program fn

end Gnosis.Language
