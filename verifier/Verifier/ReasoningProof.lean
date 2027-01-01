import Language.Tokens
import Prover.Reasoning

/-! Shared source language for R definitions, theorem schemas and proofs.
A definition can refer only to its formal parameters and earlier definitions.
A proof can refer only to local hypotheses and earlier checked theorems. -/
namespace Gnosis.Verifier.ReasoningProof
open Gnosis.Language.Tokens Gnosis.Prover.Reasoning

abbrev Patterns := List (Prod String Pattern)

private def brackets {A : Type} (p : Parser A) : Parser (List A) := do
  if !(<- accept "[") then return []
  let mut items := [<- p]
  while <- accept "," do items := (<- p) :: items
  expect "]"
  return items.reverse

def ident : Parser String := do
  let x <- identifier
  if ["bottom","and","or","def","theorem","lemma","intro","mp","first",
    "second","left","right","cases","of","pair","absurd","by","show","ensures"].contains x then
    throw s!"reserved proof name '{x}'"
  return x

-- Right associative implication. Parentheses group binary connectives.
partial def formula (symbols : List String) (defs : Patterns := []) : Parser Form := do
  let lhs <- if <- accept "(" then do
      let a <- formula symbols defs
      let f <- if <- accept "and" then do pure (Form.both a (<- formula symbols defs))
        else if <- accept "or" then do pure (Form.either a (<- formula symbols defs))
        else pure a
      expect ")"
      pure f
    else if <- accept "bottom" then pure Form.bottom
    else do
      let name <- ident
      if let some slot := symbols.idxOf? name then pure (Form.atom slot)
      else
        let some p := defs.lookup name | throw s!"unknown proposition '{name}'"
        let args <- brackets (formula symbols defs)
        let .ok sub := p.args name args | throw s!"'{name}' expects {p.params.length} arguments"
        pure (p.body.sub sub)
  if <- accept "-" then
    expect ">"
    return .arrow lhs (<- formula symbols defs)
  return lhs

private def declaration (defs : Patterns) (sep : String) : Parser (Prod String Pattern) := do
  let name <- ident
  let params <- brackets ident
  if params.eraseDups != params then throw s!"duplicate parameter in '{name}'"
  if params.any (fun x => x == name || (defs.lookup x).isSome) then
    throw s!"parameter shadows a declaration in '{name}'"
  expect sep
  return (name, .mk params (<- formula params defs))

def definitions (reserved : List String := []) : Parser Patterns := do
  let mut defs := []
  while <- accept "def" do
    let (name,p) <- declaration defs "="
    if (defs.lookup name).isSome || reserved.contains name then
      throw s!"duplicate definition '{name}'"
    defs := (name,p) :: defs
  return defs

partial def term (symbols : List String) (defs : Patterns := []) : Parser Term := do
  if <- accept "(" then
    let t <- term symbols defs
    expect ")"
    return t
  if <- accept "let" then
    let x <- ident
    expect "="
    let t <- term symbols defs
    expect "in"
    return .bind x t (<- term symbols defs)
  match <- qualified with
  | "intro" => return .intro (<- ident) (<- term symbols defs)
  | "pair" => return .pair (<- term symbols defs) (<- term symbols defs)
  | "first" => return .first (<- term symbols defs)
  | "second" => return .second (<- term symbols defs)
  | "mp" => return .mp (<- term symbols defs) (<- term symbols defs)
  | "left" => return .left (<- term symbols defs)
  | "right" => return .right (<- term symbols defs)
  | "absurd" => return .absurd (<- term symbols defs)
  | "cases" =>
    let t <- term symbols defs
    expect "of"
    let x <- ident
    expect "="
    expect ">"
    let a <- term symbols defs
    expect "|"
    let y <- ident
    expect "="
    expect ">"
    return .branches t x a y (<- term symbols defs)
  | name => return .use name (<- brackets (formula symbols defs))

private def add (lib : Library) (key : String) (p : Pattern) (t : Term) : Parser Library := do
  if (lib.lookup key).isSome then throw s!"duplicate lemma '{key}'"
  match prove lib p t with
  | .error msg => throw s!"lemma '{key}': {msg}"
  | .ok l => return (key,l) :: lib

-- Optional local helpers are closed. Even unused lemmas must replay.
def helpers (lib : Library := []) : Parser Library := do
  let mut result := lib
  while <- accept "lemma" do
    let (name,p) <- declaration [] ":"
    expect "by"
    result <- add result name p (<- term p.params)
  return result

structure Theory where
  ns : String
  defs : Patterns
  statements : Patterns

private def moduleName : Parser String := do
  expect "namespace"
  return <- qualified

def readTheory := parseAll (do
  let ns <- moduleName
  let defs <- definitions
  let statements <- declarations "theorem" (declaration defs ":")
  let names := statements.map Prod.fst
  if names.eraseDups != names || names.any (fun x => (defs.lookup x).isSome) then
    throw "duplicate theory declaration"
  return Theory.mk ns defs statements)

def Theory.check (s : Theory) (proof : String) (imports : Library := []) :
    Except String Library := parseAll (do
  if (<- moduleName) != s.ns then throw "theory and proof namespaces differ"
  let mut lib <- helpers imports
  let mut exports := []
  for (name,p) in s.statements do
    expect "show"
    expect name
    expect "by"
    lib <- add lib name p (<- term p.params s.defs)
    let some l := lib.lookup name | throw "missing theorem"
    exports := (qualify s.ns name,l) :: exports
  return exports.reverse) proof

def load (spec proof : String) (imports : Library := []) : Except String Library := do
  let t <- readTheory spec
  let exports <- t.check proof imports
  if imports.any (fun e => namespaceOf e.1 == t.ns) then
    throw s!"duplicate theory namespace '{t.ns}'"
  return imports ++ exports

end Gnosis.Verifier.ReasoningProof
