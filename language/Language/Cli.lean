import Language.CliCommand
import Language.Linking
import Language.Source

/-! Specialize a static command tree or option table to the ML fragment.
Each selected leaf runs the library's option loop and the client with
local slots for its own declarations. No argv data enters this pass. -/
namespace Gnosis.Language.Cli
open Tokens

def moduleName := "Gnosis.Cli"
def target : Target := .mk "Gnosis.Cli.advance" "event" "ahead"

private def table : Parser (List OptionDecl) := do
  expect "["
  if <- accept "]" then return []
  let mut out : List OptionDecl := []
  repeat
    let required <- accept "value"
    if !required then expect "flag"
    out := (<- parseOption out required) :: out
    if !(<- accept ",") then break
  expect "]"
  return out.reverse

def OptionDecl.longText (d : OptionDecl) := "--" ++ d.long
def OptionDecl.shortCode (d : OptionDecl) := (d.short.map Char.toNat).getD 256
def OptionDecl.kindCode (d : OptionDecl) : Nat := if d.required then 3 else 2

def OptionDecl.disjoint (a b : OptionDecl) :=
  Not (a.long.toUTF8.data.toList = b.long.toUTF8.data.toList) /\
  (a.short.isSome = true -> Not (a.short = b.short)) /\ Not (a.number = b.number)

instance (a b : OptionDecl) : Decidable (a.disjoint b) := by
  unfold OptionDecl.disjoint
  infer_instance

/-- The generated comparisons use character codes. The reference
grammar reads bytes. Check their agreement on the finite table. -/
def OptionDecl.fits (d : OptionDecl) :=
  d.long.toList.map Char.toNat == d.long.toUTF8.data.toList.map UInt8.toNat &&
  decide (d.longText.toList.length < 2^63) && decide (0 < d.number) && decide (d.number < 2^63)

def tableReady (opts : List OptionDecl) :=
  decide (opts.Pairwise OptionDecl.disjoint) && opts.all OptionDecl.fits

private def instantiate (d : OptionDecl) : Parser (List String) := do
  let mut out := []
  while !(<- get).isEmpty do
    if <- accept "opt" then
      expect "."
      let t <- nextToken
      let v <- match t with
        | "long" => pure ("\"" ++ d.longText ++ "\"")
        -- A long-only option cannot match any byte in a short cluster.
        | "short" => pure (toString d.shortCode)
        | "key" => pure (toString d.number)
        | "kind" => pure (toString d.kindCode)
        | "offset" => pure (if d.required then "1" else "0")
        | "slot" => pure d.slot
        | _ => throw s!"unknown option field '{t}'"
      out := v :: out
    else out := (<- nextToken) :: out
  return out.reverse

private def expandTable (opts : List OptionDecl) : Parser (List String) := do
  let mut out := []
  while !(<- accept "result") do
    if <- accept "each" then
      expectWords "options as opt"
      let block := (<- get).takeWhile (fun t => t != "done")
      set ((<- get).drop block.length)
      expect "done"
      for d in opts do
        let .ok (ts, _) := (instantiate d).run block | throw "invalid option field"
        out := ts.reverse ++ out
    else out := (<- nextToken) :: out
  expect "end"
  if !(<- get).isEmpty then throw "trailing library input"
  return out.reverse

def specialize (opts : List OptionDecl) : Parser (List String) :=
  if tableReady opts then expandTable opts else throw "ambiguous or unrepresentable option table"

structure Library where
  body : Stmt
  driver : List String
  quoteBody : List String

/-- Validate the template independently of clients, including both
field kinds and the no-option case. Every actual instantiation is also
parsed and type checked in its own right. -/
private def checkTemplate (driver : List String) (opts : List OptionDecl) : Except String Unit := do
  let (body, _) <- (specialize opts).run driver
  let h := Header.mk "" [moduleName, streamModule]
  let ts := ["fun","parse","(","cli_start",":","i32",")","(","cli_count",":","i32",")",":","i32","=","let"] ++
    body ++ ["0","end"]
  discard (ML.parseOpenBody [target] h ts)

def parseLibrary (text : String) : Except String Library := do
  let (h, ts) <- splitHeader text
  if h.ns != moduleName || h.imports != [streamModule] then throw "expected Gnosis.Cli library"
  let (f, rest) <- (do expect "fun"; ML.function []).run ts
  if f.name != "advance" || f.params != target.params || f.result != .i32 then
    throw "expected advance : i64 -> i64 -> i32"
  checkProgram { entry := f.name, functions := [f], moduleName }
  -- Inline only the body of a separately type-checked, closed definition.
  let (_, words) <- (expectWords "fun quoteArgument (cli_word : i32) : unit =").run rest
  let (printer, next) <- (do expect "fun"; ML.function []).run rest
  checkProgram { entry := printer.name, functions := [printer], moduleName }
  let quoteBody := words.take (words.length - next.length)
  let (_, driver) <- (expectWords "fun parse options (cli_start : i32) (cli_count : i32) = let").run next
  checkTemplate driver []
  checkTemplate driver [.mk 'f' "flag" false 1, .mk 'v' "value" true 2]
  return .mk f.body driver quoteBody

private structure Context where
  count : String
  args : String
  inputs : Bool
  tail : List String
  leaves : List Command.Leaf
  quoteBody : List String

def operandSlot (i : Nat) (index : Bool) :=
  (if index then "cli_operand" else "cli_length") ++ toString i

private def projection (ctx : Context) (path : List String) (opts : List OptionDecl)
    (operands : List Operand) (field : String) : Parser (List String) := do
  match field with
  | "first" => return ["!", "cli_index"]
  | "remaining" => return ["!", "cli_left"]
  | "invalid" => return ["!", "cli_invalid"]
  | "selected" =>
    let name <- literal
    if !ctx.leaves.any (fun l => String.intercalate " " l.1 == name) then
      throw s!"undeclared command '{name}'"
    return [toString (String.intercalate " " path == name)]
  | "operand" | "count" =>
    let name <- literal
    if let some (_,i) := operands.zipIdx.find? (fun p => p.1.name == name) then
      return ["!", operandSlot i (field == "operand")]
    if ctx.leaves.any (fun l => l.2.operands.any (fun d => d.name == name)) then return ["0"]
    throw s!"undeclared operand '{name}'"
  | "present" | "value" =>
    let name <- literal
    let wantValue := field == "value"
    if let some d := opts.find? (fun d => d.long == name) then
      if !wantValue then return ["!", d.slot, ">", "0"]
      if d.required then return ["!", d.slot]
      throw s!"flag '{name}' takes no value"
    if ctx.leaves.any (fun l => l.2.switches.any (fun s => s.option.long == name)) then
      return [if wantValue then "0" else "false"]
    throw s!"undeclared option '{name}'"
  | _ => throw s!"unknown Cli projection '{field}'"

private def projections (ctx : Context) (path : List String) (opts : List OptionDecl)
    (operands : List Operand) : Parser (List String) := do
  let mut out := []
  while !(<- get).isEmpty do
    if <- accept "Cli" then
      expect "."
      let field <- identifier
      expect ctx.args
      let ts <- projection ctx path opts operands field
      out := ")" :: ts.reverse ++ "(" :: out
    else
      let t <- nextToken
      if t == ctx.args then throw "the parsed arguments can only be used through Cli projections"
      out := t :: out
  return out.reverse

private def quoted (s : String) := "\"" ++ s ++ "\""

private def stderrText (s : String) := ["streamPutText", "2", quoted s, ";"]
private def newline := ["streamPutByte", "2", "10", ";"]

private def stderrWord (ctx : Context) (index : List String) : List String :=
  ["let","val","cli_word","="] ++ index ++ ["in"] ++ ctx.quoteBody ++ ["end",";"]

private def failure (ctx : Context) (c : Command) (path : List String) (message : List String) :=
  let name := String.intercalate " " path
  let usage := (c.usage path).flatMap fun line => stderrText line ++ newline
  ["("] ++ usage ++ stderrText (name ++ ": ") ++ message ++ newline ++
    stderrText ("Try '" ++ name ++ " --help' for more information.") ++ newline ++
    [if ctx.inputs then "0" else "1", ")"]

/-- Render one of the command's generated pages before entering the client.
A successful selector display uses the Linux -1 code. -/
private def display (ctx : Context) (lines : List String) :=
  let output := lines.flatMap fun line =>
    ["+", "streamPutText", "1", quoted line, "+", "streamPutByte", "1", "10"]
  ["if","(","0"] ++ output ++ [")","<","0","then",if ctx.inputs then "0" else "1","else"] ++
    (if ctx.inputs then ["0","-","1"] else ["0"])

/-- One-based borrowed slices, with zero reserved for an absent argument.
All but the last operand consume at most one argv entry. -/
private def slices (operands : List Operand) (tail : List String) : List String :=
  if operands.isEmpty then tail else
  let locals := operands.zipIdx.flatMap fun (_,i) =>
    ["val",operandSlot i true,"=","ref","0","val",operandSlot i false,"=","ref","0"]
  let updates := operands.zipIdx.flatMap fun (d,i) =>
    let size := if d.arity.variadic then ["!","cli_left","-",toString i] else ["1"]
    ["if","(","!","cli_left","-",toString i,")",">","0","then","(",
     operandSlot i true,":=","!","cli_index","+",toString i,";",operandSlot i false,":="] ++
     size ++ [")","else","(",")",";"]
  ["let"] ++ locals ++ ["in"] ++ updates ++ tail ++ ["end"]

/-- Emit one diagnostic prefix and one help hint for all option failures.
A recognized value key distinguishes missing and attached values. -/
private def optionError (ctx : Context) (c : Command) : List String :=
  let bad := stderrText "invalid option" ++ stderrWord ctx ["!","cli_index"] ++ ["(",")"]
  let message := c.switches.foldr (fun s rest =>
    if !s.option.required then rest else
    let label := "--" ++ s.option.long ++ " " ++ s.metaVar
    ["if","!","cli_rejected","=",toString s.option.number,"then","(",
     "if","!","cli_attached","then","streamPutText","2",quoted ("use a separate value for " ++ label),
     "else","streamPutText","2",quoted ("missing value for " ++ label),")","else","("] ++
     rest ++ [")"]) bad
  message ++ [";"]

private def missingArgument (c : Command) : List String :=
  let required := c.operands.filter (fun d => d.arity.required)
  let names := required.zipIdx.foldr (fun (d,i) rest =>
    ["if","(","!","cli_left","-",toString i,")","=","0","then",
     "streamPutText","2",quoted d.name,"else"] ++ rest) ["(",")"]
  stderrText "missing argument " ++ names ++ [";"]

private def checkedTail (ctx : Context) (c : Command) (path tail : List String) :=
  let arity := if c.unlimited then [] else
    ["if","(","!","cli_left","-",toString c.operands.length,")",">","0","then"] ++
    failure ctx c path (stderrText "too many arguments, unexpected" ++
      stderrWord ctx ["!","cli_index","+",toString c.operands.length]) ++ ["else"]
  let minimum := if c.minimum == 0 then [] else
    ["if","(","!","cli_left","-",toString c.minimum,")","<","0","then"] ++
    failure ctx c path (missingArgument c) ++ ["else"]
  let pages := c.switches.flatMap fun s =>
    if !Command.isDisplay s.option.long then [] else
    ["if","!",s.option.slot,">","0","then"] ++
      display ctx (if s.option.long == "help" then c.help path else c.usage path) ++ ["else"]
  pages ++ ["if","!","cli_invalid","then"] ++ failure ctx c path (optionError ctx c) ++
    ["else"] ++ minimum ++ arity ++ slices c.operands tail

private def leaf (lib : Library) (ctx : Context) (path : List String)
    (opts : List OptionDecl) (cmd : Option Command) (root : String) : Except String (List String) := do
  let (driver, _) <- (specialize opts).run lib.driver
  let (tail, _) <- (projections ctx path opts (cmd.map Command.operands |>.getD [])).run ctx.tail
  let body := match cmd with
    | none => "let" :: tail
    | some c => checkedTail ctx c (root :: path) ("let" :: tail)
  return ["let", "val","cli_start","=",toString (path.length + 1),
          "val","cli_count","=",ctx.count,"-",toString path.length] ++ driver ++ body ++ ["end"]

/-- Dispatch consumes a command word at each group. The application
continuation is specialized against each leaf's local argument layout. -/
private partial def dispatch (lib : Library) (ctx : Context) (root : String)
    (path : List String) (c : Command) : Except String (List String) := do
  if c.children.isEmpty then
    return <- leaf lib ctx path (c.switches.map Switch.option) (some c) root
  let full := root :: path
  let index := toString (path.length + 1)
  let branch := fun word => ["if","argEquals",index,quoted word,"then"]
  let mut cases := failure ctx c full (stderrText "unknown command" ++ stderrWord ctx [index])
  for child in c.children.reverse do
    let next <- dispatch lib ctx root (path ++ [child.name]) child
    cases := branch child.name ++ next ++ ["else"] ++ cases
  let help := display ctx (c.help full)
  return ["if","(",ctx.count,"-",toString path.length,")","=","0","then"] ++
    failure ctx c full (stderrText "missing command") ++ ["else"] ++
    branch "-h" ++ help ++ ["else"] ++ branch "--help" ++ help ++ ["else"] ++
    branch "--usage" ++ display ctx (c.usage full) ++ ["else"] ++ cases

private def client (lib : Library) (entry : String) : Parser (Prod (List String) (Option Command)) := do
  if (<- get).any (fun t => t.startsWith "cli_") then throw "reserved 'cli_' library name"
  expect "fun"
  expect entry
  expect "("
  let count <- identifier
  expectWords ": i32) : i32 = let val"
  let options <- identifier
  expect "="
  let cmd <- if <- accept "Cli" then do
      expectWords ".command"
      pure (some (<- Command.parse))
    else pure none
  let opts <- if cmd.isNone then table else pure []
  expect "val"
  let args <- identifier
  if duplicateName [options, args, count, "Cli"] then throw "ambiguous Cli binding"
  expectWords "= Cli.parse"
  expect options
  expect count
  let tail <- get
  set ([] : List String)
  let ctx := Context.mk count args (entry == "gnosis_inputs") tail
    (cmd.map (fun c => c.leaves []) |>.getD []) lib.quoteBody
  let expanded := match cmd with
    | none => leaf lib ctx [] opts none ""
    | some root => dispatch lib ctx root.name [] root
  match expanded with
  | .error msg => throw msg
  | .ok body => return (["fun",entry,"(",count,":","i32",")",":","i32","="] ++ body, cmd)

private def expand (lib : Library) (entry : String) (h : Header) (ts : List String) :
    Except String (Prod Program (Option Command)) := do
  if h.ns.isEmpty || !h.imports.contains moduleName || !h.imports.contains streamModule ||
      h.imports.length != 2 then throw "expected namespace and imports Gnosis.Cli and Gnosis.Stream"
  let ((body, cmd), _) <- (client lib entry).run ts
  let p <- ML.parseOpenBody [target] h body
  let result := Linking.link p target lib.body
  checkProgram result
  return (result, cmd)

def Installed (lib : Library) (p : Program) :=
  lookupFunction p target.name = some (.mk target.name target.params .i32 lib.body)

instance (lib : Library) (p : Program) : Decidable (Installed lib p) := by
  unfold Installed
  infer_instance

/-- Keep the command alongside the exact program specialized from it. -/
def detailed (provider : Option Library) (text : String) :
    Except String (Prod Program (Option Command)) := do
  let some lib := provider | return (<- Source.parseProgram text, none)
  let (h, ts) <- splitHeader text
  let (p, cmd) <- expand lib "gnosis_main" h ts
  if Installed lib p then return (p, cmd)
  else throw "unresolved CLI controller"

def link (lib : Library) (text : String) : Except String Program :=
  (detailed (some lib) text).map Prod.fst

theorem installed {lib : Library} {text : String} {p : Program}
    (ok : link lib text = .ok p) : Installed lib p := by
  simp only [link, detailed, bind, Except.bind, pure, Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  all_goals cases ok; assumption

def parseProgram (provider : Option Library) (text : String) : Except String Program :=
  (detailed provider text).map Prod.fst

theorem projected {provider : Option Library} {text : String} {p : Program} {cmd : Option Command}
    (ok : detailed provider text = .ok (p, cmd)) : parseProgram provider text = .ok p := by
  rw [parseProgram, ok]; rfl

/-- The selector and stream function run in separate argument views.
The ordinary ML driver calls both. Keep the stream contract and replay
relative to the selected view, with the same function table as main. -/
structure Inputs where
  selector : Program
  driver : Function
  implementation : String
  -- Retain the declaration used for this exact specialization.
  command : Option Command

def Inputs.attach (inputs : Inputs) (p : Program) : Program :=
  {p with functions := p.functions ++ inputs.selector.functions ++ [inputs.driver]}

def Inputs.application (inputs : Inputs) (p : Program) : Program :=
  {inputs.attach p with entry := "gnosis_main"}

/-- Split only at a top-level function declaration. The current ML
grammar has no nested functions. Quoted strings remain single tokens. -/
def splitInputs (lib : Library) (text : String) : Except String Inputs := do
  let (h, ts) <- splitHeader text
  if !h.imports.contains streamModule then throw "input selection requires import Gnosis.Stream"
  let "fun" :: "gnosis_inputs" :: body := ts | throw "expected fun gnosis_inputs"
  let first := body.takeWhile (fun t => t != "fun")
  let rest := body.drop first.length
  if rest.isEmpty then throw "missing program after gnosis_inputs"
  let (selector, cmd) <- expand lib "gnosis_inputs" h ("fun" :: "gnosis_inputs" :: first)
  -- Keep all stream declarations between the selector and the driver.
  -- Each export must still be covered by the reviewed bindings.
  let driverBody := (rest.reverse.takeWhile (fun t => t != "fun")).reverse
  let stream := rest.take (rest.length - driverBody.length - 1)
  if stream.isEmpty then
    throw "input selection needs a bound stream function and an explicit gnosis_main driver"
  let core := s!"namespace {h.ns} import Gnosis.Stream " ++ String.intercalate " " stream
  let p <- Source.parseProgram core
  let (driver, tail) <- (ML.function [] (p.functions ++ selector.functions)).run driverBody
  if !tail.isEmpty then throw "unexpected tokens after main"
  if driver.name != "gnosis_main" || driver.params.map Prod.snd != [.i32] || driver.result != .i32 then
    throw "expected fun gnosis_main : i32 -> i32"
  return .mk selector driver core cmd

/-- The standalone compiler accepts both the inline and the separate
startup form. The workflow chooses the form required by the binding. -/
def application (provider : Option Library) (text : String) : Except String Program := do
  let some lib := provider | Source.parseProgram text
  let (_, ts) <- splitHeader text
  if let "fun" :: "gnosis_inputs" :: _ := ts then
    let inputs <- splitInputs lib text
    return inputs.application (<- Source.parseProgram inputs.implementation)
  link lib text

end Gnosis.Language.Cli
