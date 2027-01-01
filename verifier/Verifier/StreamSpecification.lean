import Verifier.CliExitProof
import Verifier.StreamModules
import Verifier.StreamDescriptors
import Verifier.CopyExecution

/-! A specification binds one argument count, one call history and one
stream summary. All policy and postcondition names come from the file. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language
open Gnosis.Language.Tokens

structure Claim where
  name : String
  post : Post

structure Specification where
  name : String
  definitions : Definitions
  limit : Nat
  capacity : Nat
  policy : Reason.Formula
  claims : List Claim

noncomputable def Number.eval (count : Nat) (r : Result) : Number -> Nat := by
  classical
  exact fun
    | .count => count
    | .literal n => n
    | .choose test yes no => if test.holds r.values then yes else no

def Post.isRun : Post -> Bool
  | .run .. => true
  | _ => false

def Post.holds (p : Program) (cap count : Nat) (cs : Calls) (r : Result) : Post -> Prop
  | .run n code => EntryPath p (n.eval count r) cs (Int32.ofNat (code.eval count r))
  | .descriptors => Descriptors cs
  | .path input output first last =>
    MemorySteps cap cs (input.eval r.values) (output.eval r.values)
      (fun g h a => first.holds g h a /\ last.holds g h a)
  | .assertion formula => Holds formula r

def Specification.holds (spec : Specification) (p : Program) : Prop :=
  forall count calls io, count < spec.limit ->
    spec.policy.holds (Policy.environment spec.capacity count calls io) ->
    forall claim, List.Mem claim spec.claims ->
      claim.post.holds p spec.capacity count calls io

namespace SpecParser

private def specification (ns : String) (visible : Definitions) : Parser Specification := do
  let name := qualify ns (<- identifier)
  let definitions <- PredicateParser.definitions visible
  for tok in ["forall","count","calls","io","requires","count","<"] do expect tok
  let t <- nextToken
  let some limit := t.toNat? | throw s!"expected a natural number, got '{t}'"
  expect "requires"
  let params : Parameters := [("count",constant (.number .count)),
    ("calls",constant .calls),("io",constant .stream)]
  let .policy domain <- PredicateParser.evaluate definitions params
    | throw "expected an input policy"
  let some capacity := domain.capacity | throw "input policy lacks a buffer capacity"
  if limit == 0 || limit > 2147483647 then throw "invalid argument bound"
  if capacity == 0 || capacity >= 2^63 then throw "invalid buffer capacity"
  let mut claims : List Claim := []
  while <- accept "ensures" do
    let label <- identifier
    if claims.any (fun c => c.name == label) then throw s!"duplicate obligation '{label}'"
    expect ":"
    let .post post <- PredicateParser.evaluate definitions params
      | throw s!"expected a postcondition for '{label}'"
    claims := .mk label post :: claims
  expect "end"
  return {name, definitions, limit, capacity, policy := domain.formula, claims := claims.reverse}

end SpecParser

def parseSpecifications (text : String) (dependencies : List String := []) :
    Except String (List Specification) := do
  let (root, visible) <- Modules.load text dependencies
  Modules.finish root.body (do
    let cli <- Gnosis.Verifier.Cli.Grammar.parse
    if cli.isSome then discard Exits.parse
    Tokens.declarations "spec" (SpecParser.specification root.info.ns visible))

def parseSpecification (text : String) : Except String Specification := do
  let [s] <- parseSpecifications text | throw "expected one specification"
  return s

end Gnosis.Verifier.Stream.Copy
