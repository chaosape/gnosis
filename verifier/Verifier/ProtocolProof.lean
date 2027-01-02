import Prover.Portable
import Verifier.HelperSource

namespace Gnosis.Verifier.Stream.ProtocolLoop
open Gnosis.Language Gnosis.Language.Tokens Gnosis.Prover.Reasoning

abbrev Contract := Ground.Theory Spec

private def counted (edges : List Edge) : Parser (Prod StreamOp (Option Value)) := do
  let service <- nextToken
  let some op := StreamOp.all.find? (fun op => op.signature.name == service)
    | throw s!"unknown counted service '{service}'"
  let reply <- if <- accept "=" then do
    pure (some (<- EntryCase.scalar op.signature.result))
  else pure none
  let metric := Result.count op reply
  if !edges.any (fun e => e.calls.any metric.matchesCall) then
    throw "no edge contains the counted event"
  return (op,reply)

private def parseMetric (edges : List Edge) : Parser Result := do
  let events <- if (<- peek) == "[" then EntryCase.items (counted edges)
    else do pure [<- counted edges]
  expectWords "mod i32"
  match events with
  | [] => throw "expected at least one counted event"
  | [(op,r)] => return .count op r
  | _ => return .countAny events

private def parseBalance (keys : List String) : Parser Balance := do
  let measureName : Parser String := do
    let key <- identifier
    if !keys.contains key then throw s!"unknown measure {key}"
    return key
  let lhs <- measureName
  expect "="
  let mut terms := [<- measureName]
  let mut gap := 0
  while <- accept "+" do
    let tok <- peek
    if tok == "~" || tok.toNat?.isSome then
      gap <- EntryCase.number 64
      break
    terms := (<- measureName) :: terms
  if terms.contains lhs then throw "balance refers to its own left side"
  return .mk lhs terms.reverse gap

private def index (positive : Bool) : Parser Nat := do
  let x <- EntryCase.number 64
  if x < 0 || (positive && x == 0) then throw "invalid handle, offset or count"
  return x.toNat

private def observation : Parser Observation := do
  let src <- identifier
  expect "bufferByte"
  let handle <- index true
  let offset <- index false
  expect "as"
  let key <- identifier
  let offers <- EntryCase.items (do
    expect "streamPutByte"
    let fd <- EntryCase.number 32
    expect key
    expect "="
    let r <- EntryCase.number 32
    return (Int32.ofInt fd,Int32.ofInt r))
  expect "to"
  return .mk src handle offset offers (<- identifier)

def parse (helpers : List Helpers.Contract) : Parser (Option Contract) := do
  if !(<- accept "loops") then return none
  let defs <- declarations "def" (do
    let name <- ReasoningProof.ident
    expectWords "= before"
    let before <- EntryCase.requests
    let windows <- accept "windows"
    let many <- if windows then pure true else accept "buffers"
    let cap <- if many || (<- accept "buffer") then do
      let n <- EntryCase.number 64
      if n <= 0 then throw "expected positive buffer capacity"
      pure (some n.toNat)
    else pure none
    expect "start"
    let first <- identifier
    let replies <- Helpers.parseReplies
    let localReplies <- if (<- peek) != "at" then pure [] else
      declarations "at" (do
        let state <- identifier
        let rs <- Helpers.parseReplies
        if rs.isEmpty then throw "expected local replies"
        return rs.map (fun r => ((state,r.1),r.2)))
    let overrides := localReplies.flatten
    if !decide (overrides.map Prod.fst).Nodup then throw "duplicate local replies"
    let rows <- declarations "step" (Helpers.edge helpers)
    let observations <- if (<- peek) == "observe" then declarations "observe" observation else pure []
    if windows && (replies.any (fun r => r.1 == .bufferByte) ||
        overrides.any (fun r => r.1.2 == .bufferByte)) then
      throw "bufferByte replies come from the latest readable prefix"
    let edges := rows.map Prod.fst ++ observations.flatMap Observation.expand
    let uses := rows.filterMap fun r => r.2.map (fun u => (r.1,u))
    if !uses.isEmpty then
      if !many then throw "helper cases require buffers"
      if !decide edges.Nodup then throw "ambiguous helper edge"
      Helpers.checkUses helpers uses
    let extra : Metrics <- if (<- peek) != "measure" then pure [] else
      declarations "measure" (do
        let key <- identifier
        if key == "count" then throw "count is reserved for the return metric"
        expectWords "= count"
        return (key, <- parseMetric edges))
    let names := extra.map Prod.fst
    if !decide names.Nodup then throw "duplicate measure"
    expect "finish"
    let last <- identifier
    expect "after"
    let after <- EntryCase.requests
    expect "returns"
    let status : Result <- if <- accept "count" then do
      parseMetric edges
    else pure (.constant (.ofInt (<- EntryCase.number 32)))
    let link : Option ByteFlow.Link <- if <- accept "conserves" then do
      let source <- EntryCase.number 32
      expect "to"
      pure (some (.mk (.ofInt source) (.ofInt (<- EntryCase.number 32))))
    else pure none
    let progress : Option Result <- if <- accept "progress" then do
      let events <- EntryCase.items (counted edges)
      if !decide events.Nodup then throw "duplicate progress event"
      pure (some (.countAny events))
    else pure none
    let keys := match status with
      | .constant _ => names
      | .count .. | .countAny .. => "count" :: names
    let eqs <- if (<- peek) != "balance" then pure [] else declarations "balance" (parseBalance keys)
    if !decide (eqs.map Balance.lhs).Nodup then throw "duplicate balance"
    expect "end"
    for (op,_) in replies do
      if !edges.any (fun e => (overrides.lookup (e.src,op)).isNone &&
          e.calls.any (fun c => c.op == op)) then
        throw s!"unused reply declaration for {op.signature.name}"
    for ((src,op),_) in overrides do
      if !edges.any (fun e => e.src == src && e.calls.any (fun c => c.op == op)) then
        throw s!"unused local replies for {op.signature.name} at {src}"
    return (name, Spec.mk before first replies edges last after status
      (if many then none else cap) extra eqs (if many && !windows then cap else none) uses overrides
      (if windows then cap else none) observations link progress))
  let claims <- declarations "ensures" (do
    let name <- identifier
    expect ":"
    return (name, <- ReasoningProof.formula (defs.map Prod.fst)))
  expect "end"
  let theory : Contract := .mk defs claims
  if !theory.positiveClaim then throw "expected positive loop conclusion"
  return some theory

structure Outline where
  selector : Option String
  invariant : Invariant
  composition : Gnosis.Prover.Reasoning.Term
  proof : Ground.Outline

private def term : Parser Cell := do
  match <- nextToken with
  | "argc" => return .argumentCount
  | "count" => return .accumulated "count"
  | "measure" => return .accumulated (<- identifier)
  | "true" => return .lit (.bool true)
  | "false" => return .lit (.bool false)
  | "i32" => return .lit (.i32 (.ofInt (<- EntryCase.number 32)))
  | "i64" => return .lit (.i64 (.ofInt (<- EntryCase.number 64)))
  | _ => throw "expected count, measure, argc, boolean or typed integer in invariant"

def parseInvariant (d : Contract) (positional : Bool := false) : Parser Invariant := do
  let inv <- declarations "invariant" (do
    let key <- identifier
    let cells <- EntryCase.items (do
      let x <- identifier
      expect "="
      return (x, <- term))
    if !(cells.map Prod.fst).Nodup then throw "duplicate loop variable"
    let own <- accept "owns"
    let slots <- if own && (<- peek) == "[" then do pure (some (<- Helpers.shape)) else pure none
    let stage : Option Symbolic.Resource.Stage <- if own && slots.isNone then do
      match <- nextToken with
      | "empty" => pure (some .empty)
      | "live" => pure (some .live)
      | "retired" => pure (some .retired)
      | _ => throw "expected empty, live or retired"
    else pure none
    let views <- if <- accept "readable" then EntryCase.items (do
      let i <- index true
      expect "="
      return (i, <- index false))
    else pure []
    if !decide (views.map Prod.fst).Nodup then throw "duplicate readable handle"
    let pending : Option ByteFlow.Debt <- if <- accept "pending" then do
      pure (some (.pending (<- index true) (<- index false) (<- index true)))
    else pure none
    let offsets <- if <- accept "offsets" then EntryCase.items (do
      let lhs <- identifier
      expect "="
      return (lhs, <- EntryCase.number 64))
    else pure []
    if !decide (offsets.map Prod.fst).Nodup then throw "duplicate offset"
    return (key,(if positional then cells else cells.mergeSort (fun l r => l.1 <= r.1)),stage,offsets,slots,views,pending))
  if !(inv.map Prod.fst).Nodup then throw "duplicate loop state"
  let order <- if <- accept "rank" then EntryCase.items identifier else pure []
  if !decide order.Nodup then throw "duplicate state in rank"
  if !order.isEmpty && !decide (order.Perm (inv.map Prod.fst)) then
    throw "rank must list each invariant state exactly once"
  if !order.isEmpty && !d.atoms.any (fun e => e.2.progress.isSome) then throw "unused rank"
  let layout : Invariant := .mk (inv.map (fun r => (r.1,r.2.1)))
    (inv.filterMap (fun r => r.2.2.1.map (fun stage => (r.1,stage))))
    (inv.map (fun r => (r.1,r.2.2.2.1)))
    (inv.filterMap (fun r => r.2.2.2.2.1.map (fun shape => (r.1,shape))))
    (inv.filterMap (fun r => if r.2.2.2.2.2.1.isEmpty then none else some (r.1,r.2.2.2.2.2.1)))
    (inv.filterMap (fun r => r.2.2.2.2.2.2.map (fun debt => (r.1,debt)))) order
  return layout

def parseProof (plan : Option Contract) : Parser (Option Outline) := do
  let some d := plan | return none
  expectWords "loops induction"
  let selector <- if <- accept "while" then pure none else some <$> identifier
  let layout <- parseInvariant d
  let composition <- if <- accept "by" then ReasoningProof.term LoopRule.symbols else pure LoopRule.direct
  let evidence <- EntryCase.proofSection (d.atoms.map Prod.fst) "cases"
  expect "end"
  return some (.mk selector layout composition evidence)

inductive Certified (p : Program) : Option Contract -> Option Outline -> Type where
  | empty : Certified p none none
  | proved {d : Contract} {o : Outline} :
    d.positiveClaim = true ->
    (exists name body, lookupFunction p p.entry =
      some (.mk p.entry [(name,.i32)] .i32 body)) ->
    LoopRule.Proof o.composition -> Ground.Certified d (Holds p) o.proof -> Certified p (some d) (some o)

open Logic.Reasoning.Higher.Wire in
/-- Export the exact R composition tree used in this application.
Its open premises are discharged separately by the program verifier. -/
def Certified.composition {p : Program} {c : Option Contract} {o : Option Outline} :
    Certified p c o -> Option {tokens : List Nat //
      checkTokens (emit (claim LoopRule.obligation.rules LoopRule.obligation.goal).encode []) tokens = true}
  | .empty => none
  | .proved _ _ cert _ => some (.mk (portable cert.raw) cert.replay.portable)

def certify {p : Program} (typed : checkProgram p = .ok ()) (lib : Library) (rules : Helpers.Rules p) :
    (plan : Option Contract) -> (outline : Option Outline) ->
    Except String (Certified p plan outline)
  | none, none => .ok .empty
  | some d, some o => do
    let .up covered <- Statement.checkCoverage p
    if pos : d.positiveClaim then
      let some (.mk _ [(x,.i32)] .i32 s) := lookupFunction p p.entry | throw "expected i32 entry"
      if entry : lookupFunction p p.entry = some (.mk p.entry [(x,.i32)] .i32 s) then
        let cert <- LoopRule.check o.composition
        let proof <- Ground.check d (fun spec =>
          check cert typed covered entry spec o.selector o.invariant rules) o.proof lib
        return .proved pos (.intro x (.intro s entry)) cert proof
      throw "invalid entry name"
    throw "expected positive loop conclusion"
  | _, _ => .error "missing loop induction"

end Gnosis.Verifier.Stream.ProtocolLoop
