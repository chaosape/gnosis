import Verifier.FileLoop
import Verifier.FileExecution
import Verifier.FileHeap
import Verifier.Release
import Verifier.HeapBuild

/-! Untrusted producer. Export only after the independent reader has
checked the actual rendered text against the supplied IR and spec. -/
namespace Gnosis.Verifier.FileProof.Export
open Gnosis.Language Gnosis.Compiler Gnosis.Compiler.Machine Gnosis.Prover.Reasoning
open Gnosis.Verifier.Stream

private def integer (x : Int) := if x < 0 then "~" ++ toString x.natAbs else toString x

private def word : Word -> Except String String
  | .void => .ok "unit"
  | .w32 x => .ok ("i32 " ++ integer x.toInt)
  | .w64 x => .ok ("i64 " ++ integer x.toInt)
  | _ => .error "unsupported ABI word"

private def bracket (xs : List String) := "[" ++ String.intercalate ", " xs ++ "]"

private def line (e : Machine.Event) : Except String String := do
  return e.symbol ++ " " ++ bracket (<- e.args.mapM word) ++ " = " ++ (<- word e.answer)

private def renderTape (xs : Tape) : Except String String := do
  if xs.length > Limits.depth then throw "ABI event limit exceeded"
  return "[" ++ String.intercalate ",\n    " (<- xs.mapM line) ++ "]"

private def render {A : Type} {t : Ground.Theory A} {p : A -> Prop} {o : Ground.Outline}
    (mode : String) (c : Ground.Certified t p o) (runs : A -> Except String (List Tape)) :
    Except String String := do
  let rows <- c.ctx.mapM fun (key,_) => do
    let some a := t.atoms.lookup key | throw "unknown fact"
    let ts <- runs a
    return "  premise " ++ key ++ " [\n    " ++ String.intercalate ",\n    " (<- ts.mapM renderTape) ++ "]"
  let proofs <- (<- c.trees).items.mapM fun e => do
    return "  show " ++ e.name ++ " by replay \"" ++ (<- Ground.bounded e.evidence) ++ "\""
  let text := String.intercalate "\n" (["file " ++ mode] ++ rows ++ proofs ++ ["end"])
  if text.utf8ByteSize + 1 > Logic.Certificate.Input.maxBytes then throw "file size limit exceeded"
  return text

private def reads (a : EntryCase.Inputs) : Nat -> Trace Word -> Except String Tape
  | 0,_ => .error "argument tape limit exceeded"
  | n+1,.ask sym [.w32 i,.w64 k] next => do
    if sym != StreamOp.argByte.signature.symbol then return []
    let e := event (Statement.Argv.read a.sample (.ofBitVec i) (.ofBitVec k))
    return e :: (<- reads a n (next e.answer))
  | _,_ => .ok []

private def tapes (m : IR.Module) (fuel : Nat) (f : EntryCase.Family) :
    Except String (List Tape) :=
  f.inputs.mapM fun a => do
    let argc := Int32.ofNat a.sample.words.length
    let tr := IR.execute m Streams.entry [.w32 argc.toBitVec] fuel
    return (<- reads a fuel tr) ++ events f.calls

private def release {i impl proof p snapshot} (emit : EntryCase.Family -> Except String (List Tape))
    (e : Release.Evidence i impl proof p snapshot) : Except String String :=
  match e with
    | .buffer _ => throw "no executions section"
    | .execution v => render "executions" v.evidence emit
    | .scan _ v => render "executions" v.examples.derivation emit
    | .command _ v => render "executions" v.cases emit
    | .copy _ v _ => render "executions" v.examples.derivation emit

def executions {review impl proof ir} (r : Release.Receipt review impl proof ir)
    (fuel : Nat) : Except String String := do
  let some m := IR.decode ir | throw "invalid stream IR"
  let emit := tapes m fuel
  let text <- release emit r.evidence
  discard <| Streams.check r.inputs.specification ir text fuel
  return text

def memory {impl spec binding proof ir} (a : MemoryWorkflow.Build.Artifact impl spec binding proof ir) :
    Except String String := do
  let text <- render "memory" a.certificate fun c => do
    let tr := IR.execute a.module HeapIR.entry [.w64 c.input.toBitVec] Limits.depth
    let s := HeapIR.start a.input.contract.limit (c.calls.getD [])
    let run <- HeapIR.play Limits.depth s tr
    return [run.tape]
  discard <| Heap.check spec ir text Limits.depth
  return text

-- Source rows use variable names. Export the mutable locals in stack
-- order so file replay can forget the names and check actual addresses.
private def locals : Stmt -> List String
  | .local x _ _ s => x :: locals s
  | .bind _ _ s | .effect _ s | .invoke _ _ _ _ _ s => locals s
  | _ => []

private def term : ProtocolLoop.Cell -> Except String String
  | .argumentCount => return "argc"
  | .accumulated k => return if k == "count" then "count" else "measure " ++ k
  | .lit (.bool b) => return toString b
  | .lit (.i32 n) => return "i32 " ++ integer n.toInt
  | .lit (.i64 n) => return "i64 " ++ integer n.toInt
  | _ => throw "unsupported slot value"

private def invariant (names : List String) (inv : ProtocolLoop.Invariant) (state : String) :
    Except String String := do
  let cells <- names.mapM fun name => do
    let some c := (inv.layout state).lookup name | throw s!"missing local '{name}' in {state}"
    return name ++ " = " ++ (<- term c)
  let mut text := "  invariant " ++ state ++ " " ++ bracket cells
  if let some slots := inv.shapes.lookup state then
    text := text ++ " owns " ++ bracket (slots.map fun n => (n.map toString).getD "retired")
  if let some stage := inv.ownership.lookup state then
    let value <- match stage with
      | .empty => pure "empty"
      | .live => pure "live"
      | .retired => pure "retired"
      | .consumed => throw "unsupported ownership state"
    text := text ++ " owns " ++ value
  if let some views := inv.views.lookup state then
    text := text ++ " readable " ++ bracket (views.map fun (i,n) => s!"{i} = {n}")
  if let some (.pending i start len) := inv.pending.lookup state then
    text := text ++ s!" pending {i} {start} {len}"
  let offsets := (inv.offsets.lookup state).getD []
  if !offsets.isEmpty then
    text := text ++ " offsets " ++ bracket (offsets.map fun (x,n) => x ++ " = " ++ integer n)
  return text

private def loopBody {p c o} (label : Nat) (cert : ProtocolLoop.Certified p c o) :
    Except String String :=
  match cert with
  | .empty => throw "no loops section"
  | .proved (o := outline) _ _ compose selected => do
    let some fn := lookupFunction p p.entry | throw "missing entry"
    let inv := outline.invariant
    let rows <- (inv.states.map Prod.fst).mapM (invariant (locals fn.body).reverse inv)
    let rank := if inv.ranking.isEmpty then [] else ["  rank " ++ bracket inv.ranking]
    let tree <- Ground.bounded (portable compose.raw)
    let facts := selected.ctx.map (fun e => "  premise " ++ e.1)
    let goals <- (<- selected.trees).items.mapM fun e => do
      return "  show " ++ e.name ++ " by replay \"" ++ (<- Ground.bounded e.evidence) ++ "\""
    let text := String.intercalate "\n" ([s!"file loops label {label}"] ++ rows ++ rank ++ [
      "  compose by replay \"" ++ tree ++ "\""] ++ facts ++ goals ++ ["end"])
    if text.utf8ByteSize + 1 > Logic.Certificate.Input.maxBytes then throw "file size limit exceeded"
    return text

private def renderLoop {i impl proof p snapshot} (label : Nat)
    (e : Release.Evidence i impl proof p snapshot) : Except String String :=
  match e with
  | .execution v => loopBody label v.loops
  | _ => throw "no loops section"

def loops {review impl proof ir} (r : Release.Receipt review impl proof ir)
    (fuel : Nat) : Except String String := do
  let some m := IR.decode ir | throw "invalid stream IR"
  let some fn := IR.lookup m Loops.entry | throw "no entry"
  let some label := fn.layout.code.findSome? (fun line => match line with
    | .jump i => some i
    | _ => none) | throw "missing loop jump"
  let text <- renderLoop label r.evidence
  discard <| Loops.check r.inputs.specification ir text fuel
  return text

end Gnosis.Verifier.FileProof.Export
