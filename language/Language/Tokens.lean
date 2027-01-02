import Language.Core

/-! Shared ASCII token handling. Each source role has its own grammar. -/
namespace Gnosis.Language.Tokens

private def wordChar (c : Char) := c.isAlphanum || c == '_' || c == '\''

-- Long execution certificates can contain many short tokens. Accumulate
-- in reverse order so no stack frame waits for a later token. Every
-- recursive step consumes at least one input character.
private def scan (fuel : Nat) (input : List Char) (depth : Nat) (acc : List String) :
    Except String (List String) := do
  let n+1 := fuel | throw "lexer step limit exceeded"
  match input with
  | [] =>
    if depth != 0 then throw "unterminated comment"
    return acc.reverse
  | '(' :: '*' :: rest => scan n rest (depth + 1) acc
  | '*' :: ')' :: rest =>
    if depth == 0 then throw "unexpected comment terminator"
    scan n rest (depth - 1) acc
  | c :: rest =>
    if depth > 0 || c.isWhitespace then return <- scan n rest depth acc
    if c == '"' then
      let chars := rest.takeWhile (fun x => x != '"')
      if chars.any (fun x => x.toNat < 32 || x.toNat > 126 || x == '\\') then
        throw "expected printable ASCII without escapes"
      let '"' :: tail := rest.drop chars.length | throw "unterminated string literal"
      return <- scan n tail 0 (("\"" ++ String.ofList chars ++ "\"") :: acc)
    if c == '#' && rest.head? == some '"' then
      let '"' :: x :: '"' :: tail := rest | throw "expected one character"
      if x.toNat < 32 || x.toNat > 126 || x == '\\' || x == '"' then
        throw "expected printable ASCII character"
      return <- scan n tail 0 (toString x.toNat :: acc)
    if wordChar c then
      let word := input.takeWhile wordChar
      return <- scan n (input.drop word.length) 0 (String.ofList word :: acc)
    if c == ':' && rest.head? == some '=' then return <- scan n rest.tail 0 (":=" :: acc)
    if !".():;!+=-~<>[],{}|*".toList.contains c then throw s!"unexpected character {c}"
    scan n rest 0 (String.singleton c :: acc)

private def lex (input : List Char) := scan (input.length + 1) input 0 []

abbrev Parser := StateT (List String) (Except String)

def parseAll {A : Type} (p : Parser A) (text : String) : Except String A := do
  let (value, rest) <- p.run (<- lex text.toList)
  if !rest.isEmpty then throw s!"trailing input at '{rest.headD ""}'"
  return value

def peek : Parser String := do return (<- get).headD ""

def nextToken : Parser String := do
  match <- get with
  | [] => throw "unexpected end of source"
  | t :: rest => set rest; return t

def accept (word : String) : Parser Bool := do
  if (<- peek) != word then return false
  discard <| nextToken
  return true

def expect (word : String) : Parser Unit := do
  let token <- nextToken
  if word != token then throw s!"expected '{word}', found '{token}'"

/-- Match a fixed sequence of tokens with the source language lexer. -/
def expectWords (pattern : String) : Parser Unit := do
  let .ok tokens := lex pattern.toList | throw "invalid token pattern"
  for token in tokens do expect token

/-- Parse one or more top-level declarations. Each grammar supplies the
body after the keyword. Always consume the keyword before repeating. -/
def declarations {A : Type} (keyword : String) (body : Parser A) : Parser (List A) := do
  expect keyword
  let mut items := [<- body]
  while <- accept keyword do
    items := (<- body) :: items
  return items.reverse

def identifier : Parser String := do
  let name <- nextToken
  if !(name.toList.head?.any (fun c => c.isAlpha || c == '_')) ||
      ["namespace","import","val","fun","ref","in","end","let","if","then","else","while","do","case","of",
       "true","false","argEquals","streamPutText"].contains name || StreamOp.all.any (fun op => op.signature.name == name) then
    throw s!"invalid or reserved name '{name}'"
  return name

def qualify (ns name : String) := if ns.isEmpty then name else ns ++ "." ++ name

def namespaceOf (name : String) := String.intercalate "." (name.splitOn ".").dropLast

def qualifiedTail (first : String) : Parser String := do
  let mut result := first
  while <- accept "." do result := qualify result (<- identifier)
  return result

def qualified : Parser String := do qualifiedTail (<- identifier)

structure Header where
  ns : String := ""
  imports : List String := []

def streamModule := "Gnosis.Stream"

def header : Parser Header := do
  let ns <- if <- accept "namespace" then qualified else pure ""
  if ns == streamModule then throw s!"reserved namespace '{ns}'"
  let mut imports := []
  while <- accept "import" do
    let dep <- qualified
    if dep == ns then throw s!"cyclic import of '{ns}'"
    if imports.contains dep then throw s!"duplicate import '{dep}'"
    imports := dep :: imports
  return { ns, imports := imports.reverse }

def splitHeader (text : String) : Except String (Prod Header (List String)) := do
  header.run (<- lex text.toList)

/-- A short name is local. A qualified external name needs a direct import. -/
def Header.reference (h : Header) : Parser (Prod String String) := do
  let mut name <- identifier
  let mut ns := ""
  while <- accept "." do
    ns := qualify ns name
    name <- identifier
  if ns.isEmpty then return (h.ns, name)
  if ns != h.ns && !h.imports.contains ns then throw s!"namespace '{ns}' is not imported"
  return (ns, name)

def Header.contractName (h : Header) : Parser String := do
  let (ns, name) <- h.reference
  return qualify ns name

def Header.checkUses (h : Header) (names : List String) : Parser Unit := do
  for dep in h.imports do
    if !names.contains dep then throw s!"unresolved or unused import '{dep}'"

end Gnosis.Language.Tokens
