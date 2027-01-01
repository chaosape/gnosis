import Verifier.HelperContract

namespace Gnosis.Verifier.Stream.Helpers
open Gnosis.Language Gnosis.Language.Tokens Gnosis.Prover.Reasoning

def parseReplies : Parser (List (Prod StreamOp (List Value))) := do
  if (<- peek) != "replies" then return []
  let replies <- declarations "replies" (do
    let service <- nextToken
    let some op := StreamOp.all.find? (fun op => op.signature.name == service)
      | throw s!"unknown service '{service}'"
    let vs <- EntryCase.items (EntryCase.scalar op.signature.result)
    if vs.isEmpty || !decide vs.Nodup then throw "expected distinct permitted replies"
    return (op,vs))
  if !decide (replies.map Prod.fst).Nodup then throw "duplicate reply declaration"
  return replies

private def positive : Parser Nat := do
  let i <- EntryCase.number 64
  if i <= 0 then throw "expected positive handle"
  return i.toNat

private def argument : Parser Input := do
  let k <- peek
  if k == "~" || k.toNat?.isSome then return .fixed (.ofInt (<- EntryCase.number 64))
  return .handle (<- identifier)

private def slot (names : List String) : Parser Slot := do
  if names.contains (<- peek) then return .param (<- nextToken)
  if (<- peek).toNat?.isNone then throw "expected a declared handle parameter or positive handle"
  return .fixed (<- positive)

private def handles (names : List String) : Parser Slots := do
  let xs <- EntryCase.items (slot names)
  if !decide xs.Nodup then throw "duplicate handle"
  return xs

private def schedule (names : List String) : Parser Schedule := do
  let parts <- EntryCase.items (do
    if <- accept "streamRead" then
      let fd := Int32.ofInt (<- EntryCase.number 32)
      let x <- slot names
      let n <- EntryCase.number 64
      if n <= 0 then throw "expected positive streamRead size"
      expect "="
      return [Action.read fd x n.toNat (.ofInt (<- EntryCase.number 64))]
    if <- accept "bufferFree" then return [Action.drop (<- slot names)]
    return (<- EntryCase.requestGroup).map Action.service)
  return parts.flatten

def parse : Parser (List Contract) := do
  if !(<- accept "helpers") then return []
  let defs <- declarations "def" (do
    let name <- ReasoningProof.ident
    expect "="
    let arg : Arguments <- if <- accept "arguments" then do
      pure (.binary (<- argument) (<- argument))
    else do
      expect "argument"
      pure (.unary (.ofInt (<- EntryCase.number 32)))
    expect "takes"
    let names := arg.names
    if !decide names.Nodup then throw "duplicate helper parameter"
    let pre <- handles names
    if !names.all (fun k => pre.contains (.param k)) then throw "every handle parameter must be taken"
    let r <- parseReplies
    let cases <- declarations "case" (do
      let key <- identifier
      let cs <- schedule names
      expect "returns"
      let status := Int32.ofInt (<- EntryCase.number 32)
      expect "leaves"
      return Branch.mk key cs status (<- handles names))
    if !decide (cases.map Branch.name).Nodup then throw "duplicate helper case"
    if !decide (cases.map Branch.script).Nodup then throw "duplicate helper schedule"
    for (op,_) in r do
      if !cases.any (fun b => b.script.any (fun c => (c.call []).op == op)) then
        throw s!"unused helper reply declaration for {op.signature.name}"
    expect "end"
    return Contract.mk name arg pre r cases [])
  expect "end"
  if !decide (defs.map Contract.name).Nodup then throw "duplicate helper"
  return defs

private def arguments (d : Contract) : Parser Actuals := do
  if d.args.names.isEmpty then return []
  expect "("
  let mut a := []
  for k in d.args.names do
    if !a.isEmpty then expect ","
    a := (k, <- positive) :: a
  expect ")"
  let actual := a.reverse
  if !decide (ids actual d.pre).Nodup then throw "aliased helper handles"
  return actual

private def invocation (ds : List Contract) : Parser Use := do
  let key <- identifier
  let some d := ds.find? (fun d => d.name == key) | throw s!"unknown helper {key}"
  let a <- arguments d
  expect "."
  let branch <- identifier
  let some b := d.branches.find? (fun b => b.name == branch) | throw s!"unknown case {key}.{branch}"
  return .mk (d.key a b) (ids a d.pre) (ids a b.post) (instantiate a b.script) a

def edge (ds : List Contract) : Parser (Prod ProtocolLoop.Edge (Option Batch)) := do
  let src <- identifier
  if (<- peek) == "via" then
    let steps <- declarations "via" (invocation ds)
    let after <- if (<- peek) == "[" then EntryCase.requests else pure []
    expect "to"
    let batch := Batch.mk steps after
    return (.mk src (batch.script ++ after) (<- identifier), some batch)
  let cs <- EntryCase.requests
  expect "to"
  return (.mk src cs (<- identifier), none)

def Contract.used (d : Contract) (u : Use) :=
  d.branches.any fun b => d.key u.actuals b == u.key

-- A later case must follow the very same earlier outcomes. Checking
-- just the state would let one branch supply another's missing reply.
def checkUses (ds : List Contract) (uses : List (Prod ProtocolLoop.Edge Batch)) : Parser Unit := do
  for (e,batch) in uses do
    let mut prior := []
    for u in batch.steps do
      for d in ds do
        if d.used u then
          for b in d.branches do
            let needed := prior ++ [d.key u.actuals b]
            if !uses.any (fun r => r.1.src == e.src &&
                needed.isPrefixOf (r.2.steps.map Use.key)) then
              throw s!"missing helper case {d.key u.actuals b} at {e.src} after {prior}"
      prior := prior ++ [u.key]

def shape : Parser Pool.Shape :=
  EntryCase.items (do
    if <- accept "retired" then return none
    let n <- EntryCase.number 64
    if n <= 0 then throw "expected positive buffer length or retired"
    return some n.toNat)

end Gnosis.Verifier.Stream.Helpers
