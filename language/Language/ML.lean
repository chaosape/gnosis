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

mutual
private partial def atom (env : Locals) (hint : Option Ty) : Parser Typed := do
  let t <- nextToken
  if t == "(" then
    if <- accept ")" then return (.unit, .unit)
    let value <- expression env hint
    expect ")"
    return value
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
private partial def statement (env : Locals) : Parser Stmt := do
  if <- accept "let" then return <- declarations env
  if <- accept "(" then
    if <- accept ")" then return .discard .unit
    let body <- sequence env
    expect ")"
    return body
  if <- accept "if" then
    let (condition, _) <- expression env
    expect "then"
    let yes <- statement env
    expect "else"
    return .ite condition yes (<- statement env)
  if <- accept "while" then
    let (condition, _) <- expression env
    expect "do"
    return .whileDo condition (<- statement env) (.discard .unit)
  if let name :: ":=" :: rest := <- get then
    set rest
    let ty <- localType env name true
    let (value, _) <- expression env (some ty)
    return .assign name value
  let (value, _) <- expression env
  return .discard value

private partial def sequence (env : Locals) : Parser Stmt := do
  let head <- statement env
  if <- accept ";" then return .seq head (<- sequence env)
  return head

private partial def declarations (env : Locals) : Parser Stmt := do
  if <- accept "in" then
    let body <- sequence env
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
  let isRef <- accept "ref"
  let (value, ty) <- expression env (hint.map Prod.fst)
  if hint.isSome && hint != some (ty, isRef) then throw s!"incorrect type annotation for '{name}'"
  let body <- declarations ((name, ty, isRef) :: env)
  if isRef then return .local name ty value body
  return .bind name value body
end

/-- Only tail positions return from the function. A sequence or loop
inside a let uses the same scoped operational core as the original AST. -/
private def tailResult : Stmt -> Stmt
  | .discard e => .return e
  | .bind x e body => .bind x e (tailResult body)
  | .local x t e body => .local x t e (tailResult body)
  | .ite e yes no => .ite e (tailResult yes) (tailResult no)
  | .seq head tail => .seq head (tailResult tail)
  | stmt => .seq stmt (.return .unit)

private def function : Parser Function := do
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
  let body <- statement env
  return { name, params := params.reverse, result, body := tailResult body }

private def program : Parser Program := do
  let h <- header
  h.checkUses [streamModule]
  if !h.ns.isEmpty && !h.imports.contains streamModule then
    for token in (<- get) do
      if StreamOp.all.any (fun op => op.signature.name == token) then
        throw s!"'{token}' requires import {streamModule}"
  let functions <- Tokens.declarations "fun" function
  let first :: _ := functions | throw "expected a function"
  let entry := if functions.any (fun f => f.name == "gnosis_main") then "gnosis_main"
               else first.name
  return { entry, functions, moduleName := h.ns }

def parseProgram := parseAll program

end Gnosis.Language.ML
