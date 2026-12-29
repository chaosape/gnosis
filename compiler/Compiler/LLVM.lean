import Language.Core

/-! Lowering from the typed first fragment to a textual LLVM IR subset.

The compiler consumes the typed AST.  It emits one function per source
function and lowers typed runtime operations to the declared GNU ABI.  No
preservation proof for this textual target is claimed here. -/

namespace Gnosis.Compiler

open Gnosis.Language

structure Local where
  ty : Ty
  pointer : String

structure Operand where
  ty : Ty
  value : String

structure GenState where
  bodyRev : List String := []
  entryRev : List String := []
  nextTemp : Nat := 0
  nextLabel : Nat := 0

abbrev Gen (alpha : Type) := StateT GenState (Except String) alpha

def emit (line : String) : Gen Unit := do
  let state <- get
  set { state with bodyRev := line :: state.bodyRev }

def emitEntry (line : String) : Gen Unit := do
  let state <- get
  set { state with entryRev := line :: state.entryRev }

def freshTemp : Gen String := do
  let state <- get
  set { state with nextTemp := state.nextTemp + 1 }
  pure s!"%t{state.nextTemp}"

def freshLabel : Gen String := do
  let state <- get
  set { state with nextLabel := state.nextLabel + 1 }
  pure s!"L{state.nextLabel}"

def llvmType : Ty -> String
  | .unit => "void"
  | .bool => "i1"
  | .i32 | .u32 => "i32"
  | .i64 => "i64"
  | .ptr => "ptr"
  | .draw => "%Draw"
  | .bytes => "%Bytes"

def lookupLocal? (locals : List (Prod String Local)) (name : String) : Option Local :=
  (locals.find? (fun entry => entry.1 == name)).map (fun entry => entry.2)

def allocateLocal (_name : String) (ty : Ty) : Gen Local := do
  let pointer <- freshTemp
  emitEntry s!"  {pointer} = alloca {llvmType ty}"
  pure { ty := ty, pointer := pointer }

def storeOperand (operand : Operand) (pointer : String) : Gen Unit := do
  if operand.ty == .unit then
    pure ()
  else
    emit s!"  store {llvmType operand.ty} {operand.value}, ptr {pointer}"

def emitBinary (instruction : String) : Gen String := do
  let result <- freshTemp
  emit s!"  {result} = {instruction}"
  pure result

def genUnary (op : UnOp) (arg : Operand) : Gen Operand := do
  match op with
  | .i32LtZero =>
      let result <- emitBinary s!"icmp slt i32 {arg.value}, 0"
      pure { ty := .bool, value := result }
  | .i32GeZero =>
      let result <- emitBinary s!"icmp sge i32 {arg.value}, 0"
      pure { ty := .bool, value := result }
  | .i32EqZero =>
      let result <- emitBinary s!"icmp eq i32 {arg.value}, 0"
      pure { ty := .bool, value := result }
  | .i32SgtZero =>
      let result <- emitBinary s!"icmp sgt i32 {arg.value}, 0"
      pure { ty := .bool, value := result }
  | .i32ToI64 =>
      let result <- emitBinary s!"sext i32 {arg.value} to i64"
      pure { ty := .i64, value := result }
  | .i64Neg =>
      let result <- emitBinary s!"sub i64 0, {arg.value}"
      pure { ty := .i64, value := result }
  | .i64SltZero =>
      let result <- emitBinary s!"icmp slt i64 {arg.value}, 0"
      pure { ty := .bool, value := result }
  | .i64SgtZero =>
      let result <- emitBinary s!"icmp sgt i64 {arg.value}, 0"
      pure { ty := .bool, value := result }
  | .ptrIsNull =>
      let result <- emitBinary s!"icmp eq ptr {arg.value}, null"
      pure { ty := .bool, value := result }
  | .boolNot =>
      let result <- emitBinary s!"xor i1 {arg.value}, true"
      pure { ty := .bool, value := result }

def genBinary (op : BinOp) (left right : Operand) : Gen Operand := do
  match op with
  | .u32Sub =>
      let result <- emitBinary s!"sub i32 {left.value}, {right.value}"
      pure { ty := .u32, value := result }
  | .u32Eq =>
      let result <- emitBinary s!"icmp eq i32 {left.value}, {right.value}"
      pure { ty := .bool, value := result }
  | .i32Add =>
      let result <- emitBinary s!"add i32 {left.value}, {right.value}"
      pure { ty := .i32, value := result }
  | .i32Sub =>
      let result <- emitBinary s!"sub i32 {left.value}, {right.value}"
      pure { ty := .i32, value := result }
  | .i64Add =>
      let result <- emitBinary s!"add i64 {left.value}, {right.value}"
      pure { ty := .i64, value := result }
  | .i64Sub =>
      let result <- emitBinary s!"sub i64 {left.value}, {right.value}"
      pure { ty := .i64, value := result }
  | .i64Ule =>
      let result <- emitBinary s!"icmp ule i64 {left.value}, {right.value}"
      pure { ty := .bool, value := result }
  | .i64Eq =>
      let result <- emitBinary s!"icmp eq i64 {left.value}, {right.value}"
      pure { ty := .bool, value := result }

mutual

def genExpr (locals : List (Prod String Local)) : Expr -> Gen Operand
  | .var name => do
      match lookupLocal? locals name with
      | none => throw s!"cannot lower unbound variable {name}"
      | some binding =>
          if binding.ty == .unit then
            pure { ty := .unit, value := "" }
          else
            let result <- freshTemp
            emit s!"  {result} = load {llvmType binding.ty}, ptr {binding.pointer}"
            pure { ty := binding.ty, value := result }
  | .unit => pure { ty := .unit, value := "" }
  | .boolLit value => pure { ty := .bool, value := if value then "true" else "false" }
  | .i32Lit value => pure { ty := .i32, value := toString value.toInt }
  | .i64Lit value => pure { ty := .i64, value := toString value.toInt }
  | .u32Lit value => pure { ty := .u32, value := toString value.toNat }
  | .null => pure { ty := .ptr, value := "null" }
  | .unary op arg => do
      let operand <- genExpr locals arg
      genUnary op operand
  | .binary op left right => do
      let leftOperand <- genExpr locals left
      let rightOperand <- genExpr locals right
      genBinary op leftOperand rightOperand
  | .builtin op args => do
      let arguments <- genExprList locals args
      genBuiltin op arguments
  | .stream op args => do
      let arguments <- genExprList locals args
      let sig := op.signature
      if arguments.map Operand.ty != sig.args then
        throw s!"invalid arguments for {sig.name}"
      let params := arguments.map (fun arg => s!"{llvmType arg.ty} {arg.value}")
      let call := s!"call {llvmType sig.result} @{sig.symbol}({String.intercalate ", " params})"
      if sig.result == .unit then
        emit ("  " ++ call)
        pure { ty := .unit, value := "" }
      else
        let result <- emitBinary call
        pure { ty := sig.result, value := result }

def genExprList (locals : List (Prod String Local)) : List Expr -> Gen (List Operand)
  | [] => pure []
  | expression :: rest => do
      let head <- genExpr locals expression
      let tail <- genExprList locals rest
      pure (head :: tail)

def genBuiltin : Builtin -> List Operand -> Gen Operand
  | .rngOpen, [] => do
      let result <- freshTemp
      emit s!"  {result} = call i32 @gnosis_rng_open()"
      pure { ty := .i32, value := result }
  | .rngDraw, [Operand.mk .i32 handle] => do
      let status <- freshTemp
      emit s!"  {status} = call i32 @gnosis_rng_draw(i32 {handle}, ptr %rng.scratch)"
      let ok <- freshTemp
      emit s!"  {ok} = icmp eq i32 {status}, 0"
      let value <- freshTemp
      emit s!"  {value} = load i32, ptr %rng.scratch"
      let first <- freshTemp
      emit s!"  {first} = insertvalue %Draw undef, i1 {ok}, 0"
      let packed <- freshTemp
      emit s!"  {packed} = insertvalue %Draw {first}, i32 {value}, 1"
      pure { ty := .draw, value := packed }
  | .drawIsOk, [Operand.mk .draw result] => do
      let flag <- freshTemp
      emit s!"  {flag} = extractvalue %Draw {result}, 0"
      pure { ty := .bool, value := flag }
  | .drawValue, [Operand.mk .draw result] => do
      let value <- freshTemp
      emit s!"  {value} = extractvalue %Draw {result}, 1"
      pure { ty := .i32, value := value }
  | .rngClose, [Operand.mk .i32 handle] => do
      let result <- freshTemp
      emit s!"  {result} = call i32 @gnosis_rng_close(i32 {handle})"
      pure { ty := .i32, value := result }
  | .allocNode, [] => do
      let result <- freshTemp
      emit s!"  {result} = call ptr @gnosis_alloc(i64 16)"
      pure { ty := .ptr, value := result }
  | .releaseNode, [Operand.mk .ptr cell] => do
      emit s!"  call void @gnosis_release(ptr {cell})"
      pure { ty := .unit, value := "" }
  | .loadValue, [Operand.mk .ptr cell] => do
      let result <- freshTemp
      emit s!"  {result} = load i32, ptr {cell}"
      pure { ty := .i32, value := result }
  | .storeValue, [Operand.mk .ptr cell, Operand.mk .i32 value] => do
      emit s!"  store i32 {value}, ptr {cell}"
      pure { ty := .unit, value := "" }
  | .loadNext, [Operand.mk .ptr cell] => do
      let slot <- freshTemp
      emit s!"  {slot} = getelementptr %Node, ptr {cell}, i32 0, i32 1"
      let result <- freshTemp
      emit s!"  {result} = load ptr, ptr {slot}"
      pure { ty := .ptr, value := result }
  | .storeNext, [Operand.mk .ptr cell, Operand.mk .ptr next] => do
      let slot <- freshTemp
      emit s!"  {slot} = getelementptr %Node, ptr {cell}, i32 0, i32 1"
      emit s!"  store ptr {next}, ptr {slot}"
      pure { ty := .unit, value := "" }
  | .decimal, [Operand.mk .i64 value] => do
      let buffer <- freshTemp
      emitEntry s!"  {buffer} = alloca [21 x i8]"
      let base <- freshTemp
      emit s!"  {base} = getelementptr inbounds [21 x i8], ptr {buffer}, i64 0, i64 0"
      let start <- freshTemp
      emit s!"  {start} = call i64 @gnosis_format_decimal(i64 {value}, ptr {base})"
      let pointer <- freshTemp
      emit s!"  {pointer} = getelementptr inbounds i8, ptr {base}, i64 {start}"
      let length <- freshTemp
      emit s!"  {length} = sub i64 21, {start}"
      let first <- freshTemp
      emit s!"  {first} = insertvalue %Bytes undef, ptr {pointer}, 0"
      let packed <- freshTemp
      emit s!"  {packed} = insertvalue %Bytes {first}, i64 {length}, 1"
      pure { ty := .bytes, value := packed }
  | .bytesLength, [Operand.mk .bytes bytes] => do
      let result <- freshTemp
      emit s!"  {result} = extractvalue %Bytes {bytes}, 1"
      pure { ty := .i64, value := result }
  | .bytesDrop, [Operand.mk .bytes bytes, Operand.mk .i64 count] => do
      let pointer <- freshTemp
      emit s!"  {pointer} = extractvalue %Bytes {bytes}, 0"
      let length <- freshTemp
      emit s!"  {length} = extractvalue %Bytes {bytes}, 1"
      let nextPointer <- freshTemp
      emit s!"  {nextPointer} = getelementptr i8, ptr {pointer}, i64 {count}"
      let nextLength <- freshTemp
      emit s!"  {nextLength} = sub i64 {length}, {count}"
      let first <- freshTemp
      emit s!"  {first} = insertvalue %Bytes undef, ptr {nextPointer}, 0"
      let packed <- freshTemp
      emit s!"  {packed} = insertvalue %Bytes {first}, i64 {nextLength}, 1"
      pure { ty := .bytes, value := packed }
  | .stdoutWrite, [Operand.mk .bytes bytes] => do
      let pointer <- freshTemp
      emit s!"  {pointer} = extractvalue %Bytes {bytes}, 0"
      let length <- freshTemp
      emit s!"  {length} = extractvalue %Bytes {bytes}, 1"
      let result <- freshTemp
      emit s!"  {result} = call i64 @gnosis_stdout_write(ptr {pointer}, i64 {length})"
      pure { ty := .i64, value := result }
  | op, _ => throw s!"cannot lower builtin {repr op} with these operands"

def genStmt (locals : List (Prod String Local)) : Stmt -> Gen Bool
  | .discard value => do
      discard <| genExpr locals value
      pure false
  | .bind name value body => do
      let evaluated <- genExpr locals value
      let binding <- allocateLocal name evaluated.ty
      storeOperand evaluated binding.pointer
      genStmt ((name, binding) :: locals) body
  | .local name ty initial body => do
      let evaluated <- genExpr locals initial
      let binding <- allocateLocal name ty
      storeOperand { evaluated with ty := ty } binding.pointer
      genStmt ((name, binding) :: locals) body
  | .assign name value => do
      let evaluated <- genExpr locals value
      match lookupLocal? locals name with
      | none => throw s!"cannot lower assignment to {name}"
      | some binding =>
          storeOperand evaluated binding.pointer
          pure false
  | .effect value body => do
      let _ <- genExpr locals value
      genStmt locals body
  | .return value => do
      let result <- genExpr locals value
      if result.ty == .unit then
        emit "  ret void"
      else
        emit s!"  ret {llvmType result.ty} {result.value}"
      pure true
  | .ite condition thenBranch elseBranch => do
      let conditionValue <- genExpr locals condition
      let thenLabel <- freshLabel
      let elseLabel <- freshLabel
      let joinLabel <- freshLabel
      emit s!"  br i1 {conditionValue.value}, label %{thenLabel}, label %{elseLabel}"
      emit s!"{thenLabel}:"
      let thenReturns <- genStmt locals thenBranch
      if !thenReturns then
        emit s!"  br label %{joinLabel}"
      emit s!"{elseLabel}:"
      let elseReturns <- genStmt locals elseBranch
      if !elseReturns then
        emit s!"  br label %{joinLabel}"
      if thenReturns && elseReturns then
        pure true
      else
        emit s!"{joinLabel}:"
        pure false
  | .whileDo condition body after => do
      let conditionLabel <- freshLabel
      let bodyLabel <- freshLabel
      let afterLabel <- freshLabel
      emit s!"  br label %{conditionLabel}"
      emit s!"{conditionLabel}:"
      let conditionValue <- genExpr locals condition
      emit s!"  br i1 {conditionValue.value}, label %{bodyLabel}, label %{afterLabel}"
      emit s!"{bodyLabel}:"
      let bodyReturns <- genStmt locals body
      if !bodyReturns then
        emit s!"  br label %{conditionLabel}"
      emit s!"{afterLabel}:"
      genStmt locals after
  | .seq first second => do
      let firstReturns <- genStmt locals first
      if firstReturns then
        pure true
      else
        genStmt locals second

end

structure FunctionOutput where
  text : String
  state : GenState

def genFunction (fn : Function) : Except String FunctionOutput := do
  let action : Gen Bool := do
    emitEntry "  %rng.scratch = alloca i32"
    emit "  store i32 0, ptr %rng.scratch"
    let mut locals : List (Prod String Local) := []
    let mut index := 0
    for (name, ty) in fn.params do
      let pointer := s!"%p{index}"
      emitEntry s!"  {pointer} = alloca {llvmType ty}"
      emit s!"  store {llvmType ty} %arg.{name}, ptr {pointer}"
      locals := (name, { ty := ty, pointer := pointer }) :: locals
      index := index + 1
    genStmt locals fn.body
  let (terminates, state) <- action.run {}
  if !terminates then
    let body := state.bodyRev.reverse
    let body := body ++ ["  unreachable"]
    let params := fn.params.map (fun entry => s!"{llvmType entry.2} %arg.{entry.1}")
    let paramsText := String.intercalate ", " params
    let header := "define " ++ llvmType fn.result ++ " @" ++ fn.name ++
      "(" ++ paramsText ++ ") {"
    let lines := [header, "entry:"] ++ state.entryRev.reverse ++ body ++ ["}", ""]
    pure { text := String.intercalate "\n" lines, state := state }
  else
    let params := fn.params.map (fun entry => s!"{llvmType entry.2} %arg.{entry.1}")
    let paramsText := String.intercalate ", " params
    let header := "define " ++ llvmType fn.result ++ " @" ++ fn.name ++
      "(" ++ paramsText ++ ") {"
    let lines := [header, "entry:"] ++ state.entryRev.reverse ++
      state.bodyRev.reverse ++ ["}", ""]
    pure { text := String.intercalate "\n" lines, state := state }

def prelude : String := String.intercalate "\n" [
  "; Generated by the Gnosis typed AST compiler.",
  "target triple = \"x86_64-unknown-linux-gnu\"",
  "",
  "%Node = type { i32, ptr }",
  "%Bytes = type { ptr, i64 }",
  "%Draw = type { i1, i32 }",
  "",
  "declare ptr @gnosis_alloc(i64)",
  "declare void @gnosis_release(ptr)",
  "declare i32 @gnosis_rng_open()",
  "declare i32 @gnosis_rng_draw(i32, ptr)",
  "declare i32 @gnosis_rng_close(i32)",
  "declare i64 @gnosis_stdout_write(ptr, i64)",
  ""]

def formatDecimalHelper : String := String.intercalate "\n" [
  "; Fill the decimal representation and LF from the end of a 21-byte buffer.",
  "; Return the first used offset; the output length is 21 minus that offset.",
  "define internal i64 @gnosis_format_decimal(i64 %total, ptr %buf) {",
  "entry:",
  "  %lf = getelementptr i8, ptr %buf, i64 20",
  "  store i8 10, ptr %lf",
  "  %negative = icmp slt i64 %total, 0",
  "  %negated = sub i64 0, %total",
  "  %magnitude = select i1 %negative, i64 %negated, i64 %total",
  "  br label %digits",
  "digits:",
  "  %value = phi i64 [ %magnitude, %entry ], [ %quotient, %digits ]",
  "  %end = phi i64 [ 20, %entry ], [ %pos, %digits ]",
  "  %pos = sub i64 %end, 1",
  "  %rem = urem i64 %value, 10",
  "  %digit = trunc i64 %rem to i8",
  "  %ascii = add i8 %digit, 48",
  "  %slot = getelementptr i8, ptr %buf, i64 %pos",
  "  store i8 %ascii, ptr %slot",
  "  %quotient = udiv i64 %value, 10",
  "  %done = icmp eq i64 %quotient, 0",
  "  br i1 %done, label %sign, label %digits",
  "sign:",
  "  br i1 %negative, label %minus, label %write",
  "minus:",
  "  %start = sub i64 %pos, 1",
  "  %prefix = getelementptr i8, ptr %buf, i64 %start",
  "  store i8 45, ptr %prefix",
  "  br label %write",
  "write:",
  "  %offset = phi i64 [ %pos, %sign ], [ %start, %minus ]",
  "  ret i64 %offset",
  "}",
  ""]

def compileProgram (program : Program) : Except String String := do
  if program.entry == "gnosis_main" then
    match lookupFunction program program.entry with
    | some entry =>
      if entry.params.map Prod.snd != [.i32] || entry.result != .i32 then
        throw "Linux entry must have signature gnosis_main : i32 -> i32"
    | none => throw "missing Linux entry"
  let declarations := StreamOp.all.map fun op =>
    let sig := op.signature
    let args := String.intercalate ", " (sig.args.map llvmType)
    s!"declare {llvmType sig.result} @{sig.symbol}({args})\n"
  let mut functions := ""
  for fn in program.functions do
    let generated <- genFunction fn
    functions := functions ++ generated.text
  pure (prelude ++ String.join declarations ++ formatDecimalHelper ++ functions)

end Gnosis.Compiler
