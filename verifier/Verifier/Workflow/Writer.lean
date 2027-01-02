import Verifier.Workflow.Common
import Verifier.StreamUnits
import Verifier.StreamReplay
import Compiler.Publish

/-! Separate caller and writer compilation. The link check uses the
reviewed import and both emitted files before reporting a closed program. -/
namespace Gnosis.Verifier.Workflow

open Gnosis.Compiler (publish separateOutput)

open Stream.Copy.Writer.Imported in
def withReview (spec bind ws wb : String) (args : List String)
    (act : {a : Inputs} -> Review a -> IO UInt32) : IO UInt32 := do
  let some (snapshot, files) := options args
    | return <- failWith "expected optional --against FILE followed by --import FILE for each library" 2
  let inputs : Inputs := .mk (.mk (<- Limits.read spec) (<- Limits.read bind)
    (<- files.mapM (fun file : String => Limits.read file)))
    (<- Limits.read ws) (<- Limits.read wb)
  match review inputs with
  | .error msg => failWith msg
  | .ok resolved =>
    if let some text <- reviewText snapshot then
      if let .error msg := resolved.compare text then return <- failWith msg
    act resolved

def linkedStreams (impl spec bind proof wi ws wb wp : String)
    (args : List String) (output : Option String := none)
    (units : Option (Prod String String) := none) : IO UInt32 := do
  if let some dest := output then
    if !(<- separateOutput dest ([impl,spec,bind,proof,wi,ws,wb,wp] ++ args)) then
      return <- failWith "expected a separate output file" 2
  withReview spec bind ws wb args fun r => do
    match r.verify (<- Limits.read impl) (<- Limits.read proof)
        (<- Limits.read wi) (<- Limits.read wp) with
    | .error msg => failWith msg
    | .ok checked =>
      if let some (left, right) := units then
        match Stream.Copy.Writer.Imported.checkUnits checked.closed
            (<- Limits.read left) (<- Limits.read right) with
        | .error msg => return <- failWith msg
        | .ok _ => IO.println "checked both LLVM modules against the linked source definitions"
      if let some file := output then
        match checked.closed.emit Gnosis.Compiler.Machine.checked with
        | .error msg => return <- failWith msg
        | .ok emitted => publish file emitted.ir
      IO.println s!"proved {r.writer.name} for {r.writer.symbol} and resolved its calls"
      for (b,s) in r.caller.exports do
        IO.println s!"proved {s.name} for {b.entry} over all admitted finite sessions within the declared bounds"
        for claim in s.claims do IO.println s!"  checked {claim.name}"
      return 0

def emitUnit (caller : Bool) (impl ws wb output : String) : IO UInt32 := do
  if !(<- separateOutput output [impl,ws,wb]) then return <- failWith "expected a separate output file" 2
  let spec <- Limits.read ws
  let bind <- Limits.read wb
  match Stream.Copy.Writer.Imported.resolve spec bind with
  | .error msg => failWith msg
  | .ok w =>
    let build := if caller then Stream.Copy.Writer.Imported.emitCaller w
                 else Stream.Copy.Writer.Imported.emitWriter w
    match build (<- Limits.read impl) with
    | .error msg => failWith msg
    | .ok ir => publish output ir; return 0

open Stream.Copy.Writer.Imported in
def replayLinked (src inputs replies wi ws wb wp : String) : Except String Nat := do
  let w <- resolve ws wb
  let provider <- provide w wi wp
  let caller <- Gnosis.Language.ML.parseOpen [target w.symbol] src
  let p := Gnosis.Language.Linking.link caller (target w.symbol) provider.checked.stmt
  let some f := Gnosis.Language.lookupFunction p "gnosis_main" | throw "missing gnosis_main"
  if p.entry != f.name || f.params.map Prod.snd != [.i32] || f.result != .i32 then
    throw "expected gnosis_main : i32 -> i32"
  let batch <- Stream.Replay.checkBatch p inputs replies
  return batch.spec.cases.length

def checkWriter (wi ws wb wp : String) : IO UInt32 := do
  let spec <- Limits.read ws
  let bind <- Limits.read wb
  match Stream.Copy.Writer.Imported.resolve spec bind with
  | .error msg => failWith msg
  | .ok w =>
    match Stream.Copy.Writer.Imported.provide w (<- Limits.read wi) (<- Limits.read wp) with
    | .error msg => failWith msg
    | .ok _ => IO.println s!"proved {w.name} for {w.symbol}"; return 0

def checkCaller (impl spec bind proof ws wb : String) (rest : List String) : IO UInt32 := do
  withReview spec bind ws wb rest fun r => do
    match Stream.Copy.Writer.Imported.checkCaller r.caller r.writer
        (<- Limits.read impl) (<- Limits.read proof) with
    | .error msg => failWith msg
    | .ok _ =>
      IO.println s!"checked open caller, requires {r.writer.name} for {r.writer.symbol}"
      return 0

end Gnosis.Verifier.Workflow
