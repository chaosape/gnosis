import Language.ML

/-! S-expression source parser for the first typed fragment.

The notation is intentionally small and canonical.  A `.impl` file elaborates
to the same `Program` value consumed by the interpreter and compiler. -/

namespace Gnosis.Language.Source

open Gnosis.Language

inductive SExpr where
  | atom (text : String)
  | list (items : List SExpr)
  deriving Repr

private def tokenize (text : String) : List String :=
  let spaced := ((((text.replace "(" " ( ").replace ")" " ) ").replace "\n" " ")
    |>.replace "\r" " ").replace "\t" " "
  (spaced.splitOn " ").filter (fun token => !token.isEmpty)

mutual

partial def parseOne : List String -> Except String (Prod SExpr (List String))
  | [] => .error "unexpected end of source"
  | ")" :: _ => .error "unexpected closing parenthesis"
  | "(" :: rest => do
      let (items, remaining) <- parseMany rest []
      pure (.list items, remaining)
  | atom :: rest => pure (.atom atom, rest)

partial def parseMany : List String -> List SExpr ->
    Except String (Prod (List SExpr) (List String))
  | [], _items => .error "unclosed parenthesis"
  | ")" :: rest, items => pure (items.reverse, rest)
  | tokens, items => do
      let (item, remaining) <- parseOne tokens
      parseMany remaining (item :: items)

end

def parseSExpr (text : String) : Except String SExpr := do
  let (expression, remaining) <- parseOne (tokenize text)
  if remaining.isEmpty then
    pure expression
  else
    .error "trailing source after the top-level expression"

private def SExpr.expectAtom : SExpr -> Except String String
  | .atom text => pure text
  | .list _ => .error "expected an atom"

private def SExpr.expectList : SExpr -> Except String (List SExpr)
  | .list items => pure items
  | .atom _ => .error "expected a parenthesized form"

def parseTy : String -> Except String Ty
  | "unit" => .ok .unit
  | "bool" => .ok .bool
  | "i32" => .ok .i32
  | "i64" => .ok .i64
  | "u32" => .ok .u32
  | "ptr" => .ok .ptr
  | "draw" => .ok .draw
  | "bytes" => .ok .bytes
  | name => .error s!"unknown type {name}"

private def parseUnOp : String -> Except String UnOp
  | "i32LtZero" => .ok .i32LtZero
  | "i32GeZero" => .ok .i32GeZero
  | "i32EqZero" => .ok .i32EqZero
  | "i32SgtZero" => .ok .i32SgtZero
  | "i32ToI64" => .ok .i32ToI64
  | "i64Neg" => .ok .i64Neg
  | "i64SltZero" => .ok .i64SltZero
  | "i64SgtZero" => .ok .i64SgtZero
  | "ptrIsNull" => .ok .ptrIsNull
  | "boolNot" => .ok .boolNot
  | name => .error s!"unknown unary operation {name}"

private def parseBinOp : String -> Except String BinOp
  | "u32Sub" => .ok .u32Sub
  | "u32Eq" => .ok .u32Eq
  | "i32Add" => .ok .i32Add
  | "i32Sub" => .ok .i32Sub
  | "i64Add" => .ok .i64Add
  | "i64Sub" => .ok .i64Sub
  | "i64Ule" => .ok .i64Ule
  | "i64Eq" => .ok .i64Eq
  | name => .error s!"unknown binary operation {name}"

private def parseBuiltin (arity : Nat) : String -> Except String Builtin
  | "rngOpen" => .ok .rngOpen
  | "rngDraw" => .ok .rngDraw
  | "drawIsOk" => .ok .drawIsOk
  | "drawValue" => .ok .drawValue
  | "rngClose" => .ok .rngClose
  | "allocNode" => .ok .allocNode
  | "releaseNode" => .ok .releaseNode
  | "loadValue" => .ok .loadValue
  | "storeValue" => .ok .storeValue
  | "loadNext" => .ok .loadNext
  | "storeNext" => .ok .storeNext
  | "decimal" => .ok .decimal
  | "bytesLength" => .ok .bytesLength
  | "bytesDrop" => .ok .bytesDrop
  | "stdoutWrite" => .ok .stdoutWrite
  | "octets" => .ok (.memory (.octets arity))
  | name => match MemoryOp.operations.find? (fun op => op.name == name) with
    | some op => .ok (.memory op)
    | none => .error s!"unknown builtin {name}"

def parseInt32 (text : String) : Except String Int32 :=
  match text.toInt? with
  | none => .error s!"invalid i32 literal {text}"
  | some value =>
      if value < -2147483648 || value > 2147483647 then
        .error s!"i32 literal out of range: {text}"
      else
        .ok (Int32.ofInt value)

private def parseInt64 (text : String) : Except String Int64 :=
  match text.toInt? with
  | none => .error s!"invalid i64 literal {text}"
  | some value =>
      if value < -9223372036854775808 || value > 9223372036854775807 then
        .error s!"i64 literal out of range: {text}"
      else
        .ok (Int64.ofInt value)

def parseUInt32 (text : String) : Except String UInt32 :=
  match text.toNat? with
  | none => .error s!"invalid u32 literal {text}"
  | some value =>
      if value > 4294967295 then
        .error s!"u32 literal out of range: {text}"
      else
        .ok (UInt32.ofNat value)

mutual

partial def elaborateExpr (source : SExpr) : Except String Expr :=
  match source with
  | .atom "unit" => .ok .unit
  | .atom "true" => .ok (.boolLit true)
  | .atom "false" => .ok (.boolLit false)
  | .atom "null" => .ok .null
  | .atom name => .ok (.var name)
  | .list [] => .error "empty expression"
  | form@(.list (_ :: _)) => elaborateExprForm form

partial def elaborateExprForm (source : SExpr) : Except String Expr := do
  let items <- source.expectList
  match items with
  | [.atom "i32", .atom value] => do
      let value <- parseInt32 value
      pure (.i32Lit value)
  | [.atom "i64", .atom value] => do
      let value <- parseInt64 value
      pure (.i64Lit value)
  | [.atom "u32", .atom value] => do
      let value <- parseUInt32 value
      pure (.u32Lit value)
  | [.atom "unary", .atom operation, argument] => do
      let operation <- parseUnOp operation
      let argument <- elaborateExpr argument
      pure (.unary operation argument)
  | [.atom "binary", .atom operation, left, right] => do
      let operation <- parseBinOp operation
      let left <- elaborateExpr left
      let right <- elaborateExpr right
      pure (.binary operation left right)
  | .atom operation :: arguments =>
      let elaborated <- elaborateExprList arguments
      match StreamOp.all.find? (fun op => op.signature.name == operation) with
      | some op => pure (.stream op elaborated)
      | none => return .builtin (<- parseBuiltin elaborated.length operation) elaborated
  | [] => .error "empty expression form"
  | _ => .error "malformed expression form"

partial def elaborateExprList : List SExpr -> Except String (List Expr)
  | [] => pure []
  | item :: rest => do
      let head <- elaborateExpr item
      let tail <- elaborateExprList rest
      pure (head :: tail)

end

mutual

partial def elaborateStmt (source : SExpr) : Except String Stmt :=
  match source with
  | .atom _ => .error "statement must be parenthesized"
  | .list items => elaborateStmtForm items

partial def elaborateStmtForm : List SExpr -> Except String Stmt
  | [.atom "discard", value] => do return .discard (<- elaborateExpr value)
  | [.atom "bind", .atom name, value, body] => do
      let value <- elaborateExpr value
      let body <- elaborateStmt body
      pure (.bind name value body)
  | [.atom "local", .atom name, .atom ty, initial, body] => do
      let ty <- parseTy ty
      let initial <- elaborateExpr initial
      let body <- elaborateStmt body
      pure (.local name ty initial body)
  | [.atom "assign", .atom name, value] => do
      let value <- elaborateExpr value
      pure (.assign name value)
  | [.atom "effect", value, body] => do
      let value <- elaborateExpr value
      let body <- elaborateStmt body
      pure (.effect value body)
  | [.atom "return", value] => do
      let value <- elaborateExpr value
      pure (.return value)
  | [.atom "ite", condition, thenBranch, elseBranch] => do
      let condition <- elaborateExpr condition
      let thenBranch <- elaborateStmt thenBranch
      let elseBranch <- elaborateStmt elseBranch
      pure (.ite condition thenBranch elseBranch)
  | [.atom "while", condition, body, after] => do
      let condition <- elaborateExpr condition
      let body <- elaborateStmt body
      let after <- elaborateStmt after
      pure (.whileDo condition body after)
  | [.atom "unresolved"] => pure .unresolved
  | [.atom "invokeOne", .atom name, .atom fst, a, b, .atom x, f, k] => do
      return .invoke (.mk name fst none) (<- elaborateExpr a) (<- elaborateExpr b) x
        (<- elaborateStmt f) (<- elaborateStmt k)
  | [.atom "invoke", .atom name, .atom fst, .atom snd, a, b, .atom x, f, k] => do
      return .invoke (.mk name fst snd) (<- elaborateExpr a) (<- elaborateExpr b) x
        (<- elaborateStmt f) (<- elaborateStmt k)
  | [.atom "seq", first, second] => do
      let first <- elaborateStmt first
      let second <- elaborateStmt second
      pure (.seq first second)
  | _ => .error "malformed statement form"

end

private def elaborateParam (source : SExpr) : Except String (Prod String Ty) :=
  match source with
  | .list [.atom name, .atom ty] => do
      let ty <- parseTy ty
      pure (name, ty)
  | _ => .error "parameter must be (name type)"

def elaborateFunction (source : SExpr) : Except String Function := do
  let items <- source.expectList
  match items with
  | [.atom "fn", .atom name, .list params, .atom result, body] => do
      checkNativeName name
      let elaboratedParams <- params.mapM elaborateParam
      pure { name := name
             params := elaboratedParams
             result := <- parseTy result
             body := <- elaborateStmt body }
  | _ => .error "function must be (fn name (params...) result body)"

def elaborateProgram (source : SExpr) : Except String Program := do
  let items <- source.expectList
  match items with
  | .atom "program" :: .list [.atom "namespace", .atom ns] ::
      .list [.atom "entry", .atom entry] :: functions => do
      let parsed <- Tokens.parseAll Tokens.qualified ns
      if parsed != ns || ns == Tokens.streamModule then throw "invalid program namespace"
      pure { entry, functions := <- functions.mapM elaborateFunction, moduleName := ns }
  | .atom "program" :: .list [.atom "entry", .atom entry] :: functions => do
      let elaborated <- functions.mapM elaborateFunction
      pure { entry := entry, functions := elaborated }
  | _ => .error "program must start with (entry name) and list functions"

def parseProgram (text : String) : Except String Program := do
  if text.trimAsciiStart.startsWith "(" && !text.trimAsciiStart.startsWith "(*" then
    elaborateProgram (<- parseSExpr text)
  else
    ML.parseProgram text

private def formatTy : Ty -> String
  | .unit => "unit"
  | .bool => "bool"
  | .i32 => "i32"
  | .i64 => "i64"
  | .u32 => "u32"
  | .ptr => "ptr"
  | .draw => "draw"
  | .bytes => "bytes"

private def formatUnOp : UnOp -> String
  | .i32LtZero => "i32LtZero"
  | .i32GeZero => "i32GeZero"
  | .i32EqZero => "i32EqZero"
  | .i32SgtZero => "i32SgtZero"
  | .i32ToI64 => "i32ToI64"
  | .i64Neg => "i64Neg"
  | .i64SltZero => "i64SltZero"
  | .i64SgtZero => "i64SgtZero"
  | .ptrIsNull => "ptrIsNull"
  | .boolNot => "boolNot"

private def formatBinOp : BinOp -> String
  | .u32Sub => "u32Sub"
  | .u32Eq => "u32Eq"
  | .i32Add => "i32Add"
  | .i32Sub => "i32Sub"
  | .i64Add => "i64Add"
  | .i64Sub => "i64Sub"
  | .i64Ule => "i64Ule"
  | .i64Eq => "i64Eq"

private def formatBuiltin : Builtin -> String
  | .rngOpen => "rngOpen"
  | .rngDraw => "rngDraw"
  | .drawIsOk => "drawIsOk"
  | .drawValue => "drawValue"
  | .rngClose => "rngClose"
  | .allocNode => "allocNode"
  | .releaseNode => "releaseNode"
  | .loadValue => "loadValue"
  | .storeValue => "storeValue"
  | .loadNext => "loadNext"
  | .storeNext => "storeNext"
  | .decimal => "decimal"
  | .bytesLength => "bytesLength"
  | .bytesDrop => "bytesDrop"
  | .stdoutWrite => "stdoutWrite"
  | .memory op => op.name

private def parenthesize (items : List String) : String :=
  "(" ++ String.intercalate " " items ++ ")"

mutual

partial def formatExpr : Expr -> String
  | .var name => name
  | .unit => "unit"
  | .boolLit true => "true"
  | .boolLit false => "false"
  | .i32Lit value => parenthesize ["i32", toString value.toInt]
  | .i64Lit value => parenthesize ["i64", toString value.toInt]
  | .u32Lit value => parenthesize ["u32", toString value.toNat]
  | .null => "null"
  | .unary operation argument =>
      parenthesize ["unary", formatUnOp operation, formatExpr argument]
  | .binary operation left right =>
      parenthesize ["binary", formatBinOp operation, formatExpr left, formatExpr right]
  | .builtin operation arguments =>
      parenthesize (formatBuiltin operation :: arguments.map formatExpr)
  | .stream operation arguments =>
      parenthesize (operation.signature.name :: arguments.map formatExpr)

partial def formatExprList (expressions : List Expr) : List String :=
  expressions.map formatExpr

end

mutual

partial def formatStmt (indent : String) : Stmt -> String
  | .unresolved => "(unresolved)"
  | .invoke t a b x callee next =>
      let header := match t.second with
        | none => ["invokeOne", t.name, t.first]
        | some y => ["invoke", t.name, t.first, y]
      parenthesize (header ++ [formatExpr a, formatExpr b, x,
        formatStmt (indent ++ "  ") callee, formatStmt (indent ++ "  ") next])
  | .bind name value body =>
      parenthesize ["bind", name, formatExpr value,
        formatStmt (indent ++ "  ") body]
  | .local name ty initial body =>
      parenthesize ["local", name, formatTy ty, formatExpr initial,
        formatStmt (indent ++ "  ") body]
  | .discard value => parenthesize ["discard", formatExpr value]
  | .assign name value => parenthesize ["assign", name, formatExpr value]
  | .effect value body =>
      parenthesize ["effect", formatExpr value, formatStmt (indent ++ "  ") body]
  | .return value => parenthesize ["return", formatExpr value]
  | .ite condition thenBranch elseBranch =>
      parenthesize ["ite", formatExpr condition,
        formatStmt (indent ++ "  ") thenBranch,
        formatStmt (indent ++ "  ") elseBranch]
  | .whileDo condition body after =>
      parenthesize ["while", formatExpr condition,
        formatStmt (indent ++ "  ") body,
        formatStmt (indent ++ "  ") after]
  | .seq first second =>
      parenthesize ["seq", formatStmt (indent ++ "  ") first,
        formatStmt (indent ++ "  ") second]

partial def formatJust (indent : String) (statement : Stmt) : String :=
  formatStmt indent statement

end

def formatFunction (fn : Function) : String :=
  let params := fn.params.map (fun entry => parenthesize [entry.1, formatTy entry.2])
  parenthesize ["fn", fn.name, parenthesize params, formatTy fn.result,
    formatStmt "  " fn.body]

def formatProgram (program : Program) : String :=
  let ns := if program.moduleName.isEmpty then [] else [parenthesize ["namespace", program.moduleName]]
  parenthesize (["program"] ++ ns ++ [parenthesize ["entry", program.entry]] ++
    program.functions.map formatFunction)

end Gnosis.Language.Source
