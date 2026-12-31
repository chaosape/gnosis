import Language.Tokens

/-! Static command descriptions. A group dispatches on one exact word.
A leaf owns its options and an ordered, unambiguous operand layout. -/
namespace Gnosis.Language.Cli
open Tokens

structure OptionDecl where
  short : Option Char
  long : String
  required : Bool
  number : Nat
  deriving Inhabited, DecidableEq

def OptionDecl.slot (d : OptionDecl) := "cli_slot" ++ toString d.number

def literal : Parser String := do
  let '"' :: cs := (<- nextToken).toList | throw "expected a quoted string"
  return String.ofList cs.dropLast

private def nameLiteral (role : String) : Parser String := do
  let name <- literal
  if !(name.toList.head?.any Char.isAlphanum) ||
      !name.toList.all (fun x => x.isAlphanum || x == '-' || x == '_') then
    throw s!"invalid {role} name"
  return name

def parseOption (opts : List OptionDecl) (required : Bool) : Parser OptionDecl := do
  let [c] := (<- literal).toList | throw "expected one short option character"
  let name <- nameLiteral "option"
  if !c.isAlphanum || name.contains '_' then throw "invalid option name"
  if opts.any (fun d => d.short == some c || d.long == name) then throw "duplicate option name"
  return .mk (some c) name required (opts.length + 1)

inductive Arity where
  | one | optional | many | some
  deriving DecidableEq, Inhabited

def Arity.required : Arity -> Bool
  | .one | .some => true
  | _ => false

def Arity.variadic : Arity -> Bool
  | .many | .some => true
  | _ => false

structure Operand where
  name : String
  arity : Arity
  description : String
  deriving Inhabited, DecidableEq

structure Switch where
  option : OptionDecl
  metaVar : String
  description : String
  deriving Inhabited, DecidableEq

structure Command where
  name : String
  description : String
  switches : List Switch
  operands : List Operand
  children : List Command
  examples : List String
  epilog : Option String
  deriving Inhabited

-- Compare the parsed declarations recursively, including help and examples.
mutual
private def commandEq (x y : Command) : Decidable (x = y) := by
  cases x; cases y
  rename_i _ _ _ _ a _ _ _ _ _ _ b _ _
  letI := childrenEq a b
  simp only [Command.mk.injEq]
  infer_instance
private def childrenEq : (xs ys : List Command) -> Decidable (xs = ys)
  | [], [] => .isTrue rfl
  | [], _ :: _ | _ :: _, [] => .isFalse (by intro eq; contradiction)
  | x :: xs, y :: ys => by
    letI := commandEq x y
    letI := childrenEq xs ys
    simp only [List.cons.injEq]
    infer_instance
end

instance : DecidableEq Command := commandEq


namespace Command

def isDisplay (name : String) := name == "help" || name == "usage"

private def builtins (n : Nat) : List Switch :=
  [.mk (.mk (some 'h') "help" false (n + 1)) "" "Show this help and exit.",
   .mk (.mk none "usage" false (n + 2)) "" "Show the usage line and exit."]

private def aboutText : Parser String := do
  let s <- literal
  if s.trimAscii.isEmpty then throw "expected a nonempty description"
  return s.trimAscii.toString

private def operand (kind : String) (prior : List Operand) : Parser Operand := do
  let arity <- match kind with
    | "argument" => pure Arity.one
    | "optional" => pure Arity.optional
    | "many" => pure Arity.many
    | "some" => pure Arity.some
    | _ => throw s!"unknown command item '{kind}'"
  let name <- nameLiteral "operand"
  if prior.any (fun d => d.name == name) then throw s!"duplicate operand '{name}'"
  if prior.any (fun d => d.arity.variadic) then throw "variadic operand must be last"
  if arity.required && prior.any (fun d => !d.arity.required) then
    throw "required operand after optional operand"
  return .mk name arity (<- aboutText)

partial def parse : Parser Command := do
  let name <- nameLiteral "command"
  let about <- aboutText
  let mut switches : List Switch := []
  let mut operands : List Operand := []
  let mut children : List Command := []
  let mut examples := []
  let mut epilog := none
  expect "["
  if !(<- accept "]") then
    repeat
      let item <- nextToken
      if item == "example" then
        examples := (<- aboutText) :: examples
      else if item == "epilog" then
        if epilog.isSome then throw "duplicate command epilog"
        epilog := some (<- aboutText)
      else if item == "command" then
        let child <- parse
        if children.any (fun c => c.name == child.name) then
          throw s!"duplicate command '{child.name}'"
        children := child :: children
      else if item == "flag" || item == "value" then
        let opt <- parseOption (switches.map Switch.option) (item == "value")
        if opt.short == some 'h' || opt.long == "help" then throw "reserved help option"
        if opt.long == "usage" then throw "reserved usage option"
        let metaVar <- if opt.required then nameLiteral "value" else pure ""
        switches := .mk opt metaVar (<- aboutText) :: switches
      else
        operands := (<- operand item operands) :: operands
      if !(<- accept ",") then break
    expect "]"
  if !children.isEmpty && (!operands.isEmpty || !switches.isEmpty) then
    throw "declare options and operands on leaf commands"
  return .mk name about (switches.reverse ++ builtins switches.length)
    operands.reverse children.reverse examples.reverse epilog

def minimum (c : Command) := (c.operands.filter (fun d => d.arity.required)).length
def unlimited (c : Command) := c.operands.any (fun d => d.arity.variadic)

def accepts (c : Command) (n : Nat) :=
  decide (c.minimum <= n) && (c.unlimited || decide (n <= c.operands.length))

/-- Hang continuation lines under the first word. Keep metavariables,
command names and command examples intact when redirecting to a file. -/
private def wrap (indent : Nat) (words : List String) (width := 80) : List String := Id.run do
  let pad := String.ofList (List.replicate indent ' ')
  let mut lines := []
  let mut line := ""
  for word in words do
    if word.isEmpty then continue
    if line.isEmpty then line := word
    else if indent + line.length + 1 + word.length <= width then
      line := line ++ " " ++ word
    else
      lines := line :: lines
      line := word
  if line.isEmpty then return []
  return ((lines.reverse ++ [line]).zipIdx.map fun (s,i) =>
    if i == 0 then s else pad ++ s)

private def synopsis (s : Switch) : String :=
  let key := match s.option.short with
    | some ch => "-" ++ String.singleton ch
    | none => "--" ++ s.option.long
  "[" ++ key ++ (if s.option.required then " " ++ s.metaVar else "") ++ "]"

/-- One synopsis for --usage, the start of --help and usage errors. -/
def usage (c : Command) (path : List String) : List String :=
  let choices := "{" ++ String.intercalate "," (c.children.map Command.name) ++ "}"
  let positional := if c.children.isEmpty then
      (if c.operands.isEmpty then [] else ["[--]"]) ++ c.operands.map fun d =>
        let label := d.name ++ if d.arity.variadic then "..." else ""
        if d.arity.required then label else "[" ++ label ++ "]"
    else [if choices.length <= 40 then choices else "COMMAND", "..."]
  let words := path ++ c.switches.map synopsis ++ positional
  match wrap 7 words with
  | [] => []
  | line :: rest => ("usage: " ++ line) :: rest

private def heading (title : String) (lines : List String) :=
  if lines.isEmpty then [] else ["", title ++ ":"] ++ lines

private def columns (title : String) (rows : List (Prod String String)) : List String :=
  let width := min 26 (rows.foldl (fun n row => max n row.1.length) 0)
  let indent := width + 4
  let spaces := fun n => String.ofList (List.replicate n ' ')
  heading title (rows.flatMap fun (key,desc) =>
    let label := "  " ++ key
    match wrap indent (desc.splitOn " ") with
    | [] => [label]
    | first :: rest =>
      if key.length > width then label :: (spaces indent ++ first) :: rest
      else (label ++ spaces (indent - label.length) ++ first) :: rest)

private def summary (desc : String) : String :=
  let sentence := match desc.splitOn ". " with
    | first :: _ :: _ => first ++ "."
    | _ => desc
  if sentence.length <= 50 then sentence else (sentence.take 47).trimAsciiEnd.toString ++ "..."

private def optionLabel (s : Switch) : String :=
  let start := match s.option.short with
    | some ch => "-" ++ String.singleton ch ++ ", "
    | none => "    "
  start ++ "--" ++ s.option.long ++ if s.option.required then " " ++ s.metaVar else ""

def help (c : Command) (path : List String) : List String :=
  let name := String.intercalate " " path
  let commands := c.children.map fun d => (d.name, summary d.description)
  let args := c.operands.map fun d => (d.name, d.description)
  let opts := c.switches.map fun s => (optionLabel s, s.description)
  let examples := c.examples.map fun tail => "  " ++ name ++ " " ++ tail
  let hint := if c.children.isEmpty then [] else
    ["", "Run '" ++ name ++ " COMMAND --help' for help with a command."]
  c.usage path ++ [""] ++ wrap 0 (c.description.splitOn " ") ++
    columns "Commands" commands ++ columns "Arguments" args ++ columns "Options" opts ++
    heading "Examples" examples ++ hint ++
    (match c.epilog with | none => [] | some s => "" :: wrap 0 (s.splitOn " "))

abbrev Leaf := Prod (List String) Command

partial def leaves (c : Command) (path : List String) : List Leaf :=
  if c.children.isEmpty then [(path, c)]
  else c.children.flatMap fun child => child.leaves (path ++ [child.name])

end Command
/-- A binding owns one optional command, immediately after its header.
The application and binding grammars share the declaration parser. -/
def bindingCommand : Parser (Option Command) := do
  if <- accept "command" then return some (<- Command.parse)
  return none

def declared (mapping : String) : Except String (Option Command) := do
  let (_, ts) <- splitHeader mapping
  return (<- bindingCommand.run ts).1

def checkCommand (mapping : String) (actual : Option Command) :
    Except String (PLift (declared mapping = .ok actual)) := do
  match hit : declared mapping with
  | .error err => throw s!"bind: {err}"
  | .ok expected =>
    if same : expected = actual then return .up (by rw [hit, same])
    else throw "Cli.command differs from the reviewed binding"

def checkMode (usesCli : Bool) (cmd : Option Command) :
    Except String (PLift (cmd.isSome = usesCli)) :=
  if ok : cmd.isSome = usesCli then .ok (.up ok)
  else .error "checked CLI builds require a command in both .bind and .impl"

end Gnosis.Language.Cli
