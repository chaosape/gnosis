import Verifier.FinitePaths
import Verifier.ReasoningProof
import Prover.Apply
import Verifier.StreamBinding
import Language.ML

/-! Finite buffer protocols. A specification describes named heap
states, permitted returns and required executions. Proofs supply loop
heads and contracts at control-flow boundaries. The body of each block
comes from the separately parsed ML function. -/
namespace Gnosis.Verifier.Stream.BufferSource
open Gnosis.Language Gnosis.Language.Tokens Gnosis.Libraries.Memory
open Statement (Buffers.Step)
open Statement.Finite

def moduleName := "Gnosis.Buffer"

def recognizes (text : String) :=
  match splitHeader text with
  | .ok (h,_) => h.imports.contains moduleName
  | _ => false

structure Spec where
  ns : String
  name : String
  limit : Nat
  definitions : List (Prod String Heap)
  contract : Contract Heap
  cases : List (Scenario Heap)

private def natural (bound : Nat) : Parser Nat := do
  let some n := (<- nextToken).toNat? | throw "expected natural number"
  if n > bound then throw s!"number exceeds {bound}"
  return n

private def int (bound : Nat) : Parser Int := do
  let negative <- accept "~"
  let n <- natural (if negative then bound else bound - 1)
  return if negative then -(Int.ofNat n) else n

private def items {A : Type} (one : Parser A) : Parser (List A) := do
  expect "["
  if <- accept "]" then return []
  let mut xs := [<- one]
  while <- accept "," do xs := (<- one) :: xs
  expect "]"
  return xs.reverse

private def stateName (states : List (Prod String Heap)) : Parser Heap := do
  let name <- identifier
  let some h := states.lookup name | throw s!"unknown heap state '{name}'"
  return h

private def cell (limit : Nat) : Parser (Option Bytes) := do
  if <- accept "retired" then return none
  expect "uninit"
  let n <- natural limit
  if n == 0 then throw "expected a positive block size"
  return some (List.replicate n none)

private def serviceCall : Parser StreamCall := do
  if <- accept "bufferNew" then
    let size <- int (2^63)
    expect "="
    return Statement.Buffers.request (.ofInt size) (.ofInt (<- int (2^63)))
  expect "bufferFree"
  return Statement.Buffers.release (.ofInt (<- int (2^63)))

-- The current R term encoding uses unary magnitudes. Keep source
-- literals small so review and replay can materialize the formulas.
private def result (states : List (Prod String Heap)) : Parser (Prod Value Heap) := do
  let status <- int 4096
  expect "at"
  return (.i32 (.ofInt status), <- stateName states)

def parseSpec := parseAll (do
  let h <- header
  if h.ns.isEmpty || h.imports != [moduleName] then throw "expected namespace and import Gnosis.Buffer"
  expect "spec"
  let name <- identifier
  expect "limit"
  let limit <- natural 4096
  let mut states := []
  while <- accept "def" do
    let id <- identifier
    if id == "false" || states.any (fun p : Prod String Heap => p.1 == id) then
      throw "duplicate or reserved heap name"
    expectWords "= heap"
    states := (id, <- items (cell limit)) :: states
  states := states.reverse
  expect "requires"
  let initial <- stateName states
  if !initial.isEmpty then throw "process entry requires an empty initial heap"
  expect "invariant"
  let allowed <- items (stateName states)
  if !allowed.contains initial then throw "initial heap missing from invariant"
  expect "ensures"
  let exits <- items (result states)
  if exits.isEmpty || exits.any (fun r => !allowed.contains r.2) then
    throw "expected return cases within the invariant"
  let mut cases := []
  while <- accept "witness" do
    let count <- int (2^31)
    let calls <- items serviceCall
    expect "returns"
    let r <- result states
    if !exits.contains r then throw "witness violates the return condition"
    if !path (Buffer.moves limit) r.2 initial calls then throw "illegal service witness"
    cases := Scenario.mk [.i32 (.ofInt count)] calls r.1 r.2 :: cases
  if exits.any (fun r => !cases.any (fun w => (w.result,w.finish) == r)) then
    throw "missing execution witness for a return case"
  expect "end"
  return Spec.mk h.ns name limit states (.mk initial allowed exits) cases.reverse)

def parseBind (spec : Spec) (text : String) : Except String Unit := do
  let b <- parseBinding text
  if b.contract != qualify spec.ns spec.name || b.moduleName != spec.ns ||
      b.entry != "gnosis_main" then throw "expected the specified contract bound to gnosis_main"

private def label (spec : Spec) : Parser (Option Heap) := do
  if <- accept "false" then return none
  return some (<- stateName spec.definitions)

private def slot : Parser (Prod String Value) := do
  let name <- identifier
  expect ":"
  let ty <- nextToken
  expect "="
  match ty with
  | "i64" => return (name,.i64 (.ofInt (<- int (2^63))))
  | "i32" => return (name,.i32 (.ofInt (<- int (2^31))))
  | "bool" =>
    if <- accept "true" then return (name,.bool true)
    expect "false"
    return (name,.bool false)
  | _ => throw "expected i64, i32 or bool in loop invariant"

/-- Read the structure from the source. Evidence can select the
granularity of the blocks but cannot replace a statement or a guard. -/
private def outline (spec : Spec) (body : Stmt) : Parser (Outline Heap) := do
  if <- accept "block" then
    let pre <- label spec
    expect "continues"
    let out <- label spec
    expect "returns"
    let ret <- if <- accept "false" then pure [] else do
      expect "post"
      pure spec.contract.results
    return .block body pre out ret
  match body with
  | .seq x y =>
    expect "seq"
    let left <- outline spec x
    let right <- outline spec y
    expect "end"
    return .seq left right
  | .ite e x y =>
    expect "branch"
    let pre <- label spec
    let yes <- label spec
    let no <- label spec
    let left <- outline spec x
    let right <- outline spec y
    expect "end"
    return .branch e pre yes no left right
  | .whileDo e x y =>
    expect "loop"
    let pre <- label spec
    let yes <- label spec
    let no <- label spec
    let left <- outline spec x
    let right <- outline spec y
    expect "end"
    return .loop e pre yes no left right
  | _ => throw "expected block at this statement"

structure Evidence where
  heads : Heads Heap
  tree : Outline Heap
  depth : Nat
  raw : Logic.Reasoning.Higher.Wire.Raw

open Gnosis.Libraries.Memory.Allocator (heap)

def parseProof (spec : Spec) (fn : Function) (text : String)
    (lib : Gnosis.Prover.Reasoning.Library := []) := parseAll (do
  expect "namespace"
  if (<- qualified) != spec.ns then throw "proof namespace differs"
  expect "proof"
  if (<- identifier) != spec.name then throw "proof is for another contract"
  let lemmas <- ReasoningProof.helpers lib
  let mut heads := []
  while <- accept "head" do
    let h <- stateName spec.definitions
    let bindings <- items slot
    heads := (bindings,h) :: heads
  let tree <- outline spec fn.body
  expect "replay"
  let depth <- natural 4096
  expect "edges"
  expect "by"
  expect "each"
  let names <- items qualified
  expect "end"
  let goal := (tree.plan heap).goal .bot (outcomes heap spec.contract.results)
  match Gnosis.Prover.Reasoning.solve lemmas names goal with
  | .error msg => throw s!"R control edge: {msg}"
  | .ok raw => return Evidence.mk heads.reverse tree depth raw) text

end Gnosis.Verifier.Stream.BufferSource
