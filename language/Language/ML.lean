import Language.Tokens

/-! An ML surface for the typed imperative core. References in this
fragment are local slots. Passing a reference itself is unsupported. -/
namespace Gnosis.Language.ML

open Gnosis.Language.Tokens

abbrev Locals := List (Prod String (Prod Ty Bool))

private def typeName : Parser Ty := do
  match <- nextToken with
  | "i32" => return .i32
  | "i64" => return .i64
  | "bool" => return .bool
  | "unit" => return .unit
  | ty => throw s!"unsupported ML type '{ty}'"

private def localType (env : Locals) (name : String) (mutableSlot : Bool) : Parser Ty := do
  let some (_, ty, mutableVar) := env.find? (fun e => e.1 == name)
    | throw s!"unbound name '{name}'"
  if mutableSlot != mutableVar then throw s!"incorrect reference access for '{name}'"
  return ty

private def number (n : Nat) (ty : Ty) : Parser Expr := do
  match ty with
  | .i64 =>
    if n >= 2^63 then throw "literal out of range for i64"
    return .i64Lit (Int64.ofNat n)
  | .i32 =>
    if n >= 2^31 then throw "literal out of range for i32"
    return .i32Lit (Int32.ofNat n)
  | _ => throw s!"integer literal at type {ty}"

abbrev Typed := Prod Expr Ty

private def asciiLiteral : Parser (List Char) := do
  let '"' :: chars := (<- nextToken).toList | throw "expected a string literal"
  return chars.dropLast

def argTest (key : String) (test : Expr) :=
  Stmt.ite test (.discard .unit) (.assign key (.boolLit false))

def argAt (index : Expr) (i : Nat) :=
  Expr.stream .argByte [index, .i64Lit (Int64.ofNat i)]

/-- Expose the exact tests emitted by argEquals. The last test checks
the end of the argument, even when the literal is empty. -/
def argTests (key : String) (index : Expr) (chars : List Char) (start : Nat) : Stmt :=
  let endTest := argTest key (.unary .i64SltZero (argAt index (start + chars.length)))
  (chars.zipIdx start).foldr (fun (c,i) tail =>
    .seq (argTest key (.binary .i64Eq (argAt index i) (.i64Lit (Int64.ofNat c.toNat)))) tail) endTest

/-- Only literals are supported. These forms expand to ordinary typed
byte operations before checking. The index cannot have side effects. -/
def matchArg (key : String) (index : Expr) (chars : List Char) (yes no : Stmt) : Stmt :=
  .local key .bool (.boolLit true) (.seq (argTests key index chars 0) (.ite (.var key) yes no))

private def putText (fd : Int32) (chars : List Char) : Expr :=
  chars.foldl (fun status c =>
    .binary .i32Add status (.stream .putByte [.i32Lit fd, .i64Lit (Int64.ofNat c.toNat)]))
    (.i32Lit 0)

mutual
private partial def atom (env : Locals) (hint : Option Ty) : Parser Typed := do
  let t <- nextToken
  if t == "(" then
    if <- accept ")" then return (.unit, .unit)
    let value <- expression env hint
    expect ")"
    return value
  if t == "streamPutText" then
    let some fd := (<- nextToken).toNat? | throw "expected a literal descriptor"
    if fd >= 2^31 then throw "descriptor exceeds i32"
    return (putText (Int32.ofNat fd) (<- asciiLiteral), .i32)
  if t == "!" then
    let name <- identifier
    return (.var name, <- localType env name true)
  if t == "true" || t == "false" then return (.boolLit (t == "true"), .bool)
  if let some n := t.toNat? then
    let ty := hint.getD .i32
    return (<- number n ty, ty)
  if let some op := StreamOp.all.find? (fun op => op.signature.name == t) then
    let args <- op.signature.args.mapM fun ty => do
      let (a, _) <- atom env (some ty)
      return a
    return (.stream op args, op.signature.result)
  return (.var t, <- localType env t false)

private partial def expression (env : Locals) (hint : Option Ty := none) : Parser Typed := do
  let (start, ty) <- atom env hint
  let mut result := start
  while ["+", "-"].contains (<- peek) do
    let op <- nextToken
    let (right, _) <- atom env (some ty)
    let code : BinOp <- match ty with
      | .i32 => pure (if op == "+" then .i32Add else .i32Sub)
      | .i64 => pure (if op == "+" then .i64Add else .i64Sub)
      | _ => throw "expected integer operands"
    result := .binary code result right
  let cmp <- peek
  if !["=", "<", ">"].contains cmp then return (result, ty)
  discard <| nextToken
  let (right, _) <- atom env (some ty)
  match ty, cmp, right with
  | .i64, "=", _ => return (.binary .i64Eq result right, .bool)
  | .i64, ">", .i64Lit 0 => return (.unary .i64SgtZero result, .bool)
  | .i64, "<", .i64Lit 0 => return (.unary .i64SltZero result, .bool)
  | .i32, "=", .i32Lit 0 => return (.unary .i32EqZero result, .bool)
  | .i32, ">", .i32Lit 0 => return (.unary .i32SgtZero result, .bool)
  | .i32, "<", .i32Lit 0 => return (.unary .i32LtZero result, .bool)
  | _, _, _ => throw "unsupported comparison in the initial ML fragment"
end

mutual
private partial def statement (targets : List Target) (env : Locals) : Parser Stmt := do
  if <- accept "let" then return <- declarations targets env
  if <- accept "(" then
    if <- accept ")" then return .discard .unit
    let body <- sequence targets env
    expect ")"
    return body
  if <- accept "if" then
    if <- accept "argEquals" then
      let (index, ty) <- atom env (some .i32)
      if ty != .i32 then throw "expected i32 argument index"
      match index with
      | .var _ | .i32Lit _ => pure ()
      | _ => throw "expected an argument index variable or literal"
      let chars <- asciiLiteral
      expect "then"
      let key := ".match" ++ toString env.length
      let matchEnv := (key, Ty.bool, true) :: env
      let yes <- statement targets matchEnv
      expect "else"
      let no <- statement targets matchEnv
      return matchArg key index chars yes no
    let (condition, _) <- expression env
    expect "then"
    let yes <- statement targets env
    expect "else"
    return .ite condition yes (<- statement targets env)
  if <- accept "while" then
    let (condition, _) <- expression env
    expect "do"
    return .whileDo condition (<- statement targets env) (.discard .unit)
  if let name :: ":=" :: rest := <- get then
    set rest
    let ty <- localType env name true
    let (value, _) <- expression env (some ty)
    return .assign name value
  let (value, _) <- expression env
  return .discard value

private partial def sequence (targets : List Target) (env : Locals) : Parser Stmt := do
  let head <- statement targets env
  if <- accept ";" then return .seq head (<- sequence targets env)
  return head

private partial def declarations (targets : List Target) (env : Locals) : Parser Stmt := do
  if <- accept "in" then
    let body <- sequence targets env
    expect "end"
    return body
  expect "val"
  let name <- identifier
  let hint <- if <- accept ":" then do
      let ty <- typeName
      let isRef <- accept "ref"
      pure (some (ty, isRef))
    else pure none
  expect "="
  if let _ :: "." :: _ := <- get then
    let key <- qualified
    let some fn := targets.find? (fun t => t.name == key)
      | throw s!"unknown imported function '{key}'"
    let (a, left) <- atom env (some .i64)
    let (b, right) <- atom env (some .i64)
    if left != .i64 || right != .i64 then throw s!"expected two i64 arguments to '{key}'"
    if hint.isSome && hint != some (.i32, false) then throw s!"expected i32 result for '{key}'"
    return .invoke fn a b name .unresolved (<- declarations targets ((name, .i32, false) :: env))
  let isRef <- accept "ref"
  let (value, ty) <- expression env (hint.map Prod.fst)
  if hint.isSome && hint != some (ty, isRef) then throw s!"incorrect type annotation for '{name}'"
  let body <- declarations targets ((name, ty, isRef) :: env)
  if isRef then return .local name ty value body
  return .bind name value body
end

/-- Only tail positions return from the function. A sequence or loop
inside a let uses the same scoped operational core as the original AST. -/
private def tailResult : Stmt -> Stmt
  | .invoke fn a b x f k => .invoke fn a b x f (tailResult k)
  | .discard e => .return e
  | .bind x e body => .bind x e (tailResult body)
  | .local x t e body => .local x t e (tailResult body)
  | .ite e yes no => .ite e (tailResult yes) (tailResult no)
  | .seq head tail => .seq head (tailResult tail)
  | stmt => .seq stmt (.return .unit)

def function (targets : List Target) : Parser Function := do
  let name <- identifier
  let mut params := []
  let mut env : Locals := []
  while <- accept "(" do
    let x <- identifier
    expect ":"
    let ty <- typeName
    expect ")"
    params := (x, ty) :: params
    env := (x, ty, false) :: env
  expect ":"
  let result <- typeName
  expect "="
  let body <- statement targets env
  return { name, params := params.reverse, result, body := tailResult body }

private def moduleBody (targets : List Target) (h : Header) : Parser Program := do
  let modules := targets.map (fun t => namespaceOf t.name)
  h.checkUses (streamModule :: modules)
  for m in modules do
    if m.isEmpty || m == streamModule || !h.imports.contains m then
      throw s!"missing or invalid import '{m}'"
  if duplicateName (targets.map Target.name) then throw "ambiguous imported function"
  if !h.ns.isEmpty && !h.imports.contains streamModule then
    for token in (<- get) do
      if ["argEquals","streamPutText"].contains token || StreamOp.all.any (fun op => op.signature.name == token) then
        throw s!"'{token}' requires import {streamModule}"
  let functions <- Tokens.declarations "fun" (function targets)
  let first :: _ := functions | throw "expected a function"
  let entry := if functions.any (fun f => f.name == "gnosis_main") then "gnosis_main"
               else first.name
  return { entry, functions, moduleName := h.ns }

private def program (targets : List Target) : Parser Program := do
  moduleBody targets (<- header)

def parseProgram := parseAll (program [])

/-- Check local bodies against imported signatures. The placeholders are
not definitions. A closed program must pass checkProgram after linking. -/
private def checkOpen (targets : List Target) (p : Program) : Except String Program := do
  let imports := targets.map fun t => Function.mk t.name t.params .i32 .unresolved
  let table := { p with functions := p.functions ++ imports }
  if duplicateName (table.functions.map Function.name) then throw "duplicate function name"
  for f in p.functions do checkFunction table f
  return p

def parseOpen (targets : List Target) (text : String) : Except String Program := do
  checkOpen targets (<- parseAll (program targets) text)

/-- Elaborate an already tokenized module, preserving string literals
and import checks across static specialization. -/
def parseOpenBody (targets : List Target) (h : Header) (ts : List String) :
    Except String Program := do
  let (p, rest) <- (moduleBody targets h).run ts
  if !rest.isEmpty then throw s!"trailing input at '{rest.headD ""}'"
  checkOpen targets p

end Gnosis.Language.ML
