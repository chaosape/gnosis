import Language.Tokens
import Verifier.StreamPolicy
import Verifier.StreamSequent

/-! Ordered, typed, nonrecursive definitions. Each definition closes
over the earlier declarations and its own formal arguments. There is no
lookup in the caller's scope during expansion. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Verifier.Reason
open Gnosis.Language.Tokens

inductive SortName where
  | stream | calls | nat | bytes | prop | context | o
  deriving DecidableEq, Repr

inductive Number where
  | count
  | literal (n : Nat)
  | choose (test : Formula) (yes no : Nat)
  deriving DecidableEq, Repr

inductive Post where
  | run (argument code : Number)
  | descriptors
  | path (input output : Word) (first last : Sequent)
  | assertion (formula : Formula)

inductive Value where
  | stream
  | calls
  | number (n : Number)
  | bytes (w : Word)
  | context (g : Side)
  | linear (a : Goal)
  | descriptorTrace
  | quote (s : Sequent)
  | endpoints (first last : Sequent)
  | policy (p : Policy)
  | post (p : Post)

def Value.sort : Value -> SortName
  | .stream => .stream
  | .calls => .calls
  | .bytes _ => .bytes
  | .context _ => .context
  | .number _ => .nat
  | .linear _ | .descriptorTrace => .o
  | _ => .prop

def reason (p : Formula) : Value := .post (.assertion p)

structure Expression where
  sort : SortName
  eval : List Value -> Except String Value

structure Definition where
  name : String
  sorts : List SortName
  result : SortName
  expand : List Value -> Except String Value

abbrev Definitions := List Definition
abbrev Parameters := List (Prod String Expression)

def constant (v : Value) : Expression := .mk v.sort (fun _ => .ok v)

def Definition.apply (d : Definition) (args : List Expression) : Except String Expression := do
  if args.map Expression.sort != d.sorts then
    throw s!"'{d.name}' expected {repr d.sorts}, got {repr (args.map Expression.sort)}"
  return .mk d.result (fun env => do
    let value <- d.expand (<- args.mapM (fun a => a.eval env))
    if value.sort != d.result then throw s!"invalid result type for '{d.name}'"
    return value)

def predicateAt (defs : Definitions) (key : String) : Except String Formula := do
  let some d := defs.find? (fun d => d.name == key)
    | throw s!"unknown predicate '{key}'"
  let e <- d.apply [constant .stream]
  let .post (.assertion f) <- e.eval [] | throw s!"'{key}' is not a reasoning predicate"
  return f

private def unary (name : String) (arg result : SortName)
    (op : Value -> Except String Value) : Definition :=
  .mk name [arg] result fun
    | [v] => op v
    | _ => .error s!"wrong arity for '{name}'"

private def projection (name : String) (v : Value) : Definition :=
  unary name .stream v.sort (fun _ => .ok v)

private def buffered : List Value -> Except String Value
  | [.number (.literal cap), .number (.literal 0), .number (.literal 1), .calls, .stream] =>
    .ok (.policy (.mk (some cap) Policy.stdin))
  | [.number (.literal cap), .number (.literal 1), .number .count, .calls, .stream] =>
    .ok (.policy (.mk (some cap) Policy.files))
  | _ => .error "unsupported buffer capacity or operand range"

/-- Primitive vocabulary, independent of all names chosen by the client.
The stream and call arguments denote the two universally bound inputs. -/
def library : Definitions :=
  [projection "received" (.bytes (.var 0)), projection "accepted" (.bytes (.var 1)),
   projection "pending" (.bytes (.var 2)), projection "failed" (reason (.atom 0)),
   projection "stopped" (reason (.atom 1)),
   unary "pack" .context .o (fun
     | .context g => .ok (.linear (.pack g))
     | _ => .error "pack requires a finite context"),
   .mk "allocationFailure" [.nat,.calls,.stream] .prop (fun
     | [.number (.literal cap),.calls,.stream] => .ok (.policy (.mk (some cap) Policy.noMemory))
     | _ => .error "expected fixed capacity"),
   .mk "bufferedInputs" [.nat,.nat,.nat,.calls,.stream] .prop buffered,
   .mk "runs" [.nat,.calls,.nat] .prop (fun
     | [.number n,.calls,.number code] => .ok (.post (.run n code))
     | _ => .error "invalid execution arguments"),
   unary "descriptorTrace" .calls .o (fun
     | .calls => .ok .descriptorTrace
     | _ => .error "expected a call history"),
   .mk "memorySteps" [.calls,.bytes,.bytes,.prop] .prop (fun
     | [.calls,.bytes a,.bytes b,.endpoints first last] => .ok (.post (.path a b first last))
     | _ => .error "memorySteps requires a pair of endpoint sequents")]

private def binaryValue (op : String) (l r : Value) : Except String Value := do
  match op, l, r with
  | "+", .bytes a, .bytes b => return .bytes (.append a b)
  | "*", .linear a, .linear b => return .linear (.tensor a b)
  | "=", .bytes a, .bytes b => return reason (.eq a b)
  | "=", .number .count, .number (.literal 0) => return .policy (.mk none Policy.noArgs)
  | "<", .number (.literal 0), .number .count => return .policy (.mk none Policy.hasArgs)
  | "and", .quote a, .quote b => return .endpoints a b
  | "and", .policy a, .policy b => return .policy (<- a.merge b .conj)
  | "or", .policy a, .policy b => return .policy (<- a.merge b .disj)
  | "and", .post (.assertion a), .post (.assertion b) => return reason (.conj a b)
  | "or", .post (.assertion a), .post (.assertion b) => return reason (.disj a b)
  | "-", .post (.assertion a), .post (.assertion b) => return reason (.imp a b)
  | _, _, _ => throw s!"unsupported operands for '{op}'"

namespace PredicateParser

private def liftResult {A : Type} (x : Except String A) : Parser A :=
  match x with
  | .ok a => pure a
  | .error msg => throw msg

private def fresh (defs : Definitions) : Parser String := do
  let name <- identifier
  if ["not","and","or","def","spec","forall","requires","ensures","stream",
      "bytes","prop","io","count","calls","nat","context","o"].contains name then
    throw s!"reserved name '{name}'"
  if defs.any (fun d => d.name == name) then throw s!"duplicate or shadowed definition '{name}'"
  return name

private def sortName : Parser SortName := do
  match <- nextToken with
  | "nat" => return .nat
  | "stream" => return .stream
  | "bytes" => return .bytes
  | "calls" => return .calls
  | "o" => return .o
  | "context" => return .context
  | "prop" => return .prop
  | t => throw s!"unknown type '{t}'"

private def combine (op : String) (a b : Expression) : Parser Expression := do
  let some result := (match op, a.sort, b.sort with
    | "+", .bytes, .bytes => some SortName.bytes
    | "*", .o, .o => some .o
    | "=", .bytes, .bytes | "=", .nat, .nat | "<", .nat, .nat => some .prop
    | "and", .prop, .prop | "or", .prop, .prop | "-", .prop, .prop => some .prop
    | _, _, _ => none)
    | throw s!"wrong types for '{op}'"
  return .mk result (fun env => do binaryValue op (<- a.eval env) (<- b.eval env))

private def precedence : String -> Nat
  | "-" => 1
  | "or" => 2
  | "and" => 3
  | "=" | "<" => 4
  | "+" | "*" => 5
  | _ => 0

private def variableAt (params : Parameters) (name : String) : Parser Expression := do
  let some (_,x) := params.find? (fun e => e.1 == name)
    | throw s!"unknown parameter '{name}'"
  return x

mutual
private partial def atom (defs : Definitions) (params : Parameters) : Parser Expression := do
  let name <- nextToken
  match name with
  | "(" =>
    let x <- expression defs params 1
    expect ")"
    return x
  | "[" => expect "]"; return constant (.bytes .nil)
  | "false" => return constant (reason .bot)
  | "true" => return constant (reason truth)
  | "not" => combine "-" (<- expression defs params 4) (constant (reason .bot))
  | "if" =>
    let c <- expression defs params 1
    expect "then"
    let yes <- atom defs params
    expect "else"
    let no <- atom defs params
    if c.sort != .prop || yes.sort != .nat || no.sort != .nat then
      throw "expected proposition and two natural status codes"
    return .mk .nat (fun env => do
      let .post (.assertion p) <- c.eval env | throw "invalid status test"
      let .number (.literal a) <- yes.eval env | throw "expected constant status"
      let .number (.literal b) <- no.eval env | throw "expected constant status"
      return .number (.choose p a b))
  | "fun" =>
    let g <- fresh defs
    let h <- fresh defs
    let a <- fresh defs
    if g == h || g == a || h == a || params.any (fun x => [g,h,a].contains x.1) then
      throw "shadowed endpoint binder"
    expect "="
    expect ">"
    let body <- expression defs ((g,constant (.context .before)) ::
      (h,constant (.context .after)) :: (a,constant (.linear .action)) :: params) 1
    if body.sort != .prop then throw "expected endpoint proposition"
    return body
  | "{" =>
    let g <- if <- accept "[" then do
        expect "]"
        pure (constant (.context .empty))
      else variableAt params (<- identifier)
    for tok in [";","[","]","|","-"] do expect tok
    let goal <- expression defs params 1
    expect "}"
    if g.sort != .context || goal.sort != .o then throw "expected finite context and SL formula"
    return .mk .prop (fun env => do
      let .context side <- g.eval env | throw "expected finite context"
      match <- goal.eval env with
      | .descriptorTrace =>
        if side != .empty then throw "descriptor trace requires an empty context"
        return .post .descriptors
      | .linear f => return .quote (.mk side f)
      | _ => throw "expected SL formula")
  | _ =>
    if let some n := name.toNat? then return constant (.number (.literal n))
    if let some (_, x) := params.find? (fun e => e.1 == name) then return x
    let full <- qualifiedTail name
    let some d := defs.find? (fun d => d.name == full)
      | throw s!"unknown parameter or predicate '{full}'"
    let args <- d.sorts.mapM fun _ => atom defs params
    liftResult (d.apply args)

private partial def expression (defs : Definitions) (params : Parameters)
    (minimum : Nat) : Parser Expression := do
  let mut x <- atom defs params
  while precedence (<- peek) >= minimum do
    let op <- nextToken
    if op == "+" || op == "*" then expect op
    if op == "-" then expect ">"
    let y <- expression defs params (if op == "-" || op == "*" then precedence op else precedence op + 1)
    x <- combine op x y
  return x
end

def evaluate (defs : Definitions) (params : Parameters) : Parser Value := do
  liftResult ((<- expression defs params 1).eval [])

def definitions (visible : Definitions) : Parser Definitions := do
  let mut defs := visible.reverse
  while <- accept "def" do
    let name <- fresh defs
    let mut params : Parameters := []
    while <- accept "(" do
      let x <- fresh defs
      if x == name || params.any (fun e => e.1 == x) then throw s!"shadowed parameter '{x}'"
      expect ":"
      let ty <- sortName
      expect ")"
      let slot := params.length
      params := (x, .mk ty (fun env => match env[slot]? with
        | some v => .ok v
        | none => .error "missing predicate argument")) :: params
    expect ":"
    let result <- sortName
    expect "="
    let body <- expression defs params 1
    if body.sort != result then throw s!"wrong result type for '{name}'"
    defs := .mk name (params.reverse.map (fun p => p.2.sort)) result body.eval :: defs
  return defs.reverse

end PredicateParser
end Gnosis.Verifier.Stream.Copy
