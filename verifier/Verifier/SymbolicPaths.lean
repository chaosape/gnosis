import Verifier.SymbolicStatement
import Verifier.EntryCase

/-! A path family describes an exact trace and status, parameterized
by Boolean observations, independent environment choices and a proved
block. The application chooses the events, the cases and the R proof. -/
namespace Gnosis.Verifier.Stream.Symbolic
open Gnosis.Language Gnosis.Language.Tokens
open EntryCase (items number)

abbrev Keys := List String

def subsets : Keys -> List Keys
  | [] => [[]]
  | x :: xs =>
    let rest := subsets xs
    rest ++ rest.map (x :: .)

theorem exhaustive (xs : Keys) (test : String -> Bool) :
    List.Mem (xs.filter test) (subsets xs) := by
  induction xs with
  | nil => exact .head _
  | cons x xs ih =>
    rw [subsets, List.filter_cons]
    split
    . exact List.mem_append_right _ (List.mem_map.mpr (.intro _ (.intro ih rfl)))
    . exact List.mem_append_left _ ih

inductive Guard where
  | yes
  | test (key : String)
  | neg (g : Guard)
  | both (g h : Guard)
  | either (g h : Guard)

def Guard.eval (keys : Keys) : Guard -> Bool
  | .yes => true
  | .test x => keys.contains x
  | .neg a => !(a.eval keys)
  | .both a b => a.eval keys && b.eval keys
  | .either a b => a.eval keys || b.eval keys

structure Choice (A : Type) where
  guard : Guard
  pass : A
  fail : A

def Choice.eval {A : Type} (keys : Keys) (c : Choice A) :=
  if c.guard.eval keys then c.pass else c.fail

inductive Action where
  | call (op : StreamOp) (args : List Term) (reply : Choice Term)
  | block

def Action.eval (keys : Keys) : Action -> Event
  | .block => .block
  | .call op args r => .call op args (r.eval keys)

structure Domain where
  count : Option Nat
  first : Option (List UInt8)
  tags : Keys

structure Family where
  domains : List Domain
  choices : Keys
  chunks : List (Prod Guard (List Action))
  status : Choice Int32

def Family.trace (f : Family) (keys : Keys) : Trace :=
  f.chunks.flatMap fun (g,es) => if g.eval keys then es.map (Action.eval keys) else []

abbrev Theory := Gnosis.Prover.Reasoning.Ground.Theory Family

abbrev Tests := List (Prod String Guard)

partial def condition (scope : Tests) : Parser Guard := do
  if <- accept "not" then return .neg (<- condition scope)
  if <- accept "(" then
    let a <- condition scope
    let b <- if <- accept "and" then do pure (Guard.both a (<- condition scope))
      else do expect "or"; pure (Guard.either a (<- condition scope))
    expect ")"
    return b
  let x <- identifier
  let some g := scope.lookup x | throw s!"unknown condition '{x}'"
  return g

private def choice {A : Type} (scope : Tests) (parse : Parser A) : Parser (Choice A) := do
  if <- accept "if" then
    let g <- condition scope
    expect "then"
    let a <- parse
    expect "else"
    return .mk g a (<- parse)
  let a <- parse
  return .mk .yes a a

private def input (values : Keys) : Ty -> Parser Term
  | .i32 => do
    if <- accept "cursor" then return .param "cursor" 1 0
    return .lit (.i32 (.ofInt (<- number 32)))
  | .i64 => do
    if values.contains (<- peek) then return .long (<- nextToken)
    return .lit (.i64 (.ofInt (<- number 64)))
  | _ => throw "unsupported path argument"

private def event (block : String) (values : Keys) (scope : Tests) : Parser Action := do
  let name <- nextToken
  if name == block then return .block
  let some op := StreamOp.all.find? (fun op => op.signature.name == name)
    | throw s!"unknown operation '{name}'"
  let args <- op.signature.args.mapM (input values)
  if op.signature.result == .unit then return .call op args (.mk .yes (.lit .unit) (.lit .unit))
  expect "="
  return .call op args (<- choice scope (input [] op.signature.result))

private def family (block : String) (values keys : Keys) : Parser Family := do
  expect "operands"
  let (domains, tags) <- (do
    if <- accept "any" then return ([Domain.mk none none []], [])
    if <- accept "optional" then
      let word := (<- Gnosis.Language.Cli.literal).toUTF8.data.toList
      if word.contains 0 then throw "NUL in operand"
      expect "as"
      let tag <- identifier
      return ([Domain.mk (some 0) none [], .mk (some 1) (some word) [tag]], [tag])
    let some n := (<- nextToken).toNat? | throw "expected operand count, optional word or any"
    if n + 1 >= 2^31 then throw "operand count exceeds signed range"
    return ([Domain.mk (some n) none []], []))
  let choices <- if <- accept "forall" then items identifier else pure []
  let vars := keys ++ tags ++ choices
  if !vars.Nodup || vars.contains "not" then throw "ambiguous path variable"
  let mut scope : Tests := vars.map fun x => (x, .test x)
  while <- accept "let" do
    let x <- identifier
    if (scope.lookup x).isSome || x == "not" then throw s!"ambiguous test '{x}'"
    expect "="
    scope := (x, <- condition scope) :: scope
  let mut chunks := []
  repeat
    let g <- if <- accept "when" then condition scope else pure Guard.yes
    let es <- items (event block values scope)
    chunks := (g,es) :: chunks
    if !(<- accept "+") then break
    expect "+"
  expect "returns"
  let status <- choice scope (do return Int32.ofInt (<- number 32))
  return .mk domains choices chunks.reverse status

def theory (block : String) (values keys : Keys) : Parser Theory := do
  let atoms <- declarations "def" (do
    let x <- ReasoningProof.ident
    expect "="
    return (x, <- family block values keys))
  let symbols := atoms.map Prod.fst
  let claims <- declarations "ensures" (do
    let x <- identifier
    expect ":"
    return (x, <- ReasoningProof.formula symbols))
  expect "end"
  let result : Theory := .mk atoms claims
  if !result.positiveClaim then throw "expected a positive path claim"
  return result

def Every {A : Type} (xs : List A) (q : A -> Prop) :=
  forall x, List.Mem x xs -> q x

def checkAll {A : Type} {q : A -> Prop} (test : (x : A) -> Except String (PLift (q x))) :
    (xs : List A) -> Except String (PLift (Every xs q))
  | [] => .ok (.up (fun _ h => nomatch h))
  | x :: xs => do
    let .up head <- test x
    let .up tail <- checkAll test xs
    return .up (by
      intro y hit
      cases hit with
      | head => exact head
      | tail _ h => exact tail _ h)

end Gnosis.Verifier.Stream.Symbolic
