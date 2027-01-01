import Runtime.HeapABI
import Compiler.Words
import Language.NativeNames

/-! Lowering from the typed first fragment to a textual LLVM IR subset.

The compiler consumes the typed AST.  It emits one function per source
function and lowers typed runtime operations to the declared GNU ABI. See IRAgreement for
the checked build and the semantics of the decoded instruction subset. -/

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
  heap : Bool := false
  root : Bool := false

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

/-- Keep ABI names intact. ML primes are legal in quoted LLVM names.
The printer rejects any exported spelling outside this alphabet. -/
def symbol (name : String) : String :=
  if name.contains '\'' || name.toList.head?.any Char.isDigit then
    "\"" ++ name ++ "\""
  else name

def lookupLocal? (locals : List (Prod String Local)) (name : String) : Option Local :=
  (locals.find? (fun entry => entry.1 == name)).map (fun entry => entry.2)

def allocateLocal (_name : String) (ty : Ty) : Gen Local := do
  if ty == .unit then return { ty, pointer := "" }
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
  let instruction := Machine.unary op arg.value "0" "0" "null" "true"
  let result <- emitBinary instruction.render
  pure { ty := op.resultType, value := result }

def genBinary (op : BinOp) (left right : Operand) : Gen Operand := do
  let result <- emitBinary (Machine.binary op left.value right.value).render
  pure { ty := op.resultType, value := result }

def emitStream (op : StreamOp) (arguments : List Operand) : Gen Operand := do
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

def emitHeap (op : Runtime.HeapABI.Service) (args : List Operand) : Gen Operand := do
  if args.map Operand.ty != op.args then throw s!"invalid operands for {op.name}"
  let params := args.map (fun arg => s!"{llvmType arg.ty} {arg.value}")
  let call := s!"call {llvmType op.result} @{op.name}({String.intercalate ", " params})"
  if op.result == .unit then
    emit ("  " ++ call)
    return .mk .unit ""
  return .mk op.result (<- emitBinary call)

def emitChoice (guard : Gen Operand) (yes no : Gen Bool) : Gen Bool := do
    let conditionValue <- guard
    let thenLabel <- freshLabel
    let elseLabel <- freshLabel
    let joinLabel <- freshLabel
    emit s!"  br i1 {conditionValue.value}, label %{thenLabel}, label %{elseLabel}"
    emit s!"{thenLabel}:"
    let thenReturns <- yes
    if !thenReturns then
      emit s!"  br label %{joinLabel}"
    emit s!"{elseLabel}:"
    let elseReturns <- no
    if !elseReturns then
      emit s!"  br label %{joinLabel}"
    if thenReturns && elseReturns then
      pure true
    else
      emit s!"{joinLabel}:"
      pure false

def emitLoop (guard : Gen Operand) (body after : Gen Bool) : Gen Bool := do
    let conditionLabel <- freshLabel
    let bodyLabel <- freshLabel
    let afterLabel <- freshLabel
    emit s!"  br label %{conditionLabel}"
    emit s!"{conditionLabel}:"
    let conditionValue <- guard
    emit s!"  br i1 {conditionValue.value}, label %{bodyLabel}, label %{afterLabel}"
    emit s!"{bodyLabel}:"
    let bodyReturns <- body
    if !bodyReturns then
      emit s!"  br label %{conditionLabel}"
    emit s!"{afterLabel}:"
    after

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
      emitStream op (<- genExprList locals args)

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
      -- List.drop saturates. Reject a negative count before any pointer arithmetic.
      let negative <- emitBinary s!"icmp slt i64 {count}, 0"
      let bad <- freshLabel
      let good <- freshLabel
      emit s!"  br i1 {negative}, label %{bad}, label %{good}"
      emit s!"{bad}:"
      emit "  call void @llvm.trap()"
      emit "  unreachable"
      emit s!"{good}:"
      let fits <- emitBinary s!"icmp ule i64 {count}, {length}"
      let drop <- emitBinary s!"select i1 {fits}, i64 {count}, i64 {length}"
      let nextPointer <- emitBinary s!"getelementptr i8, ptr {pointer}, i64 {drop}"
      let nextLength <- emitBinary s!"sub i64 {length}, {drop}"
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
  | .memory op, args => do
      if !(<- get).heap then throw "byte allocator operations require checked memory lowering"
      match op with
      | .octets n =>
        if n != args.length then throw "wrong literal length"
        let mut bytes <- emitHeap .literal [.mk .i64 (toString n)]
        for arg in args do bytes <- emitHeap .appendByte [bytes,arg]
        return bytes
      | _ => emitHeap (.memory op) args
  | op, _ => throw s!"cannot lower builtin {repr op} with these operands"

def genStmt (locals : List (Prod String Local)) : Stmt -> Gen Bool
  | .unresolved => throw "unresolved import"
  | .invoke t a b x _ next => do
      let left <- genExpr locals a
      let right <- genExpr locals b
      let target := if (<- get).heap then "gnosis_local_" ++ t.name else t.name
      let value <- match t.second with
        | none => emitBinary s!"call i32 @{symbol target}(i32 {left.value})"
        | some _ => emitBinary s!"call i32 @{symbol target}(i64 {left.value}, i64 {right.value})"
      let binding <- allocateLocal x .i32
      storeOperand (.mk .i32 value) binding.pointer
      genStmt ((x, binding) :: locals) next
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
      let ty := if (<- get).heap then Runtime.HeapABI.lower ty else ty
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
      let v <- genExpr locals value
      let result <- if (<- get).root then emitHeap .leave [v] else pure v
      if result.ty == .unit then
        emit "  ret void"
      else
        emit s!"  ret {llvmType result.ty} {result.value}"
      pure true
  | .ite condition thenBranch elseBranch =>
      emitChoice (genExpr locals condition) (genStmt locals thenBranch) (genStmt locals elseBranch)
  | .whileDo condition body after =>
      emitLoop (genExpr locals condition) (genStmt locals body) (genStmt locals after)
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

def emitFunction (name : String) (params : List (Prod String Ty)) (result : Ty)
    (code : List (Prod String Local) -> Gen Bool) : Except String FunctionOutput := do
  checkNativeName name
  if name.isEmpty || !name.toList.all (fun c => c.isAlphanum || "_.$-'".toList.contains c) then
    throw "invalid LLVM function name"
  if params.any (fun entry => entry.2 == .unit) then
    throw "unit parameters have no LLVM ABI representation"
  let action : Gen Bool := do
    emitEntry "  %rng.scratch = alloca i32"
    emit "  store i32 0, ptr %rng.scratch"
    let mut locals : List (Prod String Local) := []
    let mut index := 0
    for (name, ty) in params do
      let pointer := s!"%p{index}"
      emitEntry s!"  {pointer} = alloca {llvmType ty}"
      emit s!"  store {llvmType ty} %arg.{index}, ptr {pointer}"
      locals := (name, { ty := ty, pointer := pointer }) :: locals
      index := index + 1
    code locals
  let (terminates, state) <- action.run {}
  let args := params.zipIdx.map (fun (entry, i) => s!"{llvmType entry.2} %arg.{i}")
  let header := "define " ++ llvmType result ++ " @" ++ symbol name ++
    "(" ++ String.intercalate ", " args ++ ") {"
  let body := state.bodyRev.reverse ++ (if terminates then [] else ["  unreachable"])
  let lines := [header, "entry:"] ++ state.entryRev.reverse ++ body ++ ["}", ""]
  pure { text := String.intercalate "\n" lines, state := state }

def genFunction (fn : Function) : Except String FunctionOutput :=
  emitFunction fn.name fn.params fn.result (fun locals => genStmt locals fn.body)

def prelude : String := String.intercalate "\n" [
  "; Generated by the Gnosis typed AST compiler.",
  "target triple = \"x86_64-unknown-linux-gnu\"",
  "",
  "%Node = type { i32, ptr }",
  "%Bytes = type { ptr, i64 }",
  "%Draw = type { i1, i32 }",
  "",
  "declare void @llvm.trap()",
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

def validate (program : Program) : Except String Unit := do
  checkProgram program
  if program.entry == "gnosis_main" then
    match lookupFunction program program.entry with
    | some entry =>
      if entry.params.map Prod.snd != [.i32] || entry.result != .i32 then
        throw "Linux entry must have signature gnosis_main : i32 -> i32"
    | none => throw "missing Linux entry"

def moduleHeader : String :=
  let declarations := StreamOp.all.map fun op =>
    let sig := op.signature
    let args := String.intercalate ", " (sig.args.map llvmType)
    s!"declare {llvmType sig.result} @{sig.symbol}({args})\n"
  prelude ++ String.join declarations ++ formatDecimalHelper

def definitions : List Function -> Except String String
  | [] => .ok ""
  | f :: fs => do
    let generated <- genFunction f
    return generated.text ++ (<- definitions fs)

def compileProgram (program : Program) : Except String String := do
  validate program
  return moduleHeader ++ (<- definitions program.functions)

end Gnosis.Compiler
