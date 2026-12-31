import Verifier.StreamUnits

open Gnosis.Language
open Gnosis.Verifier.Stream.Copy.Writer.Imported

namespace ImportedWriterTests

private def inputs : Inputs :=
  .mk (.mk (include_str "../../tests/integration/stream-client/Copy.spec")
    (include_str "../../tests/integration/stream-client/Copy.bind") [])
    (include_str "../../libraries/streams/Writer.spec")
    (include_str "../../libraries/streams/Writer.bind")

private def impl := include_str "../../tests/integration/stream-client/Copy.impl"
private def proof := include_str "../../tests/integration/stream-client/Copy.proof"
private def writer := include_str "../../libraries/streams/Writer.impl"
private def evidence := include_str "../../libraries/streams/Writer.proof"
private def other := include_str "../../tests/integration/stream-client/Countdown.impl"
private def fresh := include_str "../../tests/integration/stream-client/Countdown.proof"

-- Reuse the same checked open caller and its LLVM text across two
-- different providers. Compare to an independent parse and full replay.
private def replace : Except String Bool := do
  let r <- review inputs
  let c <- checkCaller r.caller r.writer impl proof
  let callerIR <- emitCaller r.writer impl
  let a <- provide r.writer writer evidence
  let .up old <- link c a
  let left <- emitWriter r.writer writer
  discard (checkUnits old callerIR left)
  let b <- provide r.writer other fresh
  let .up new <- link c b
  let right <- emitWriter r.writer other
  let pair <- checkUnits new callerIR right
  let again <- review inputs
  discard (again.compare r.render)
  let replay <- again.verify impl proof other fresh
  let ir <- replay.closed.emit Gnosis.Compiler.Machine.checked
  return left != right && pair.compiled.ir == ir.ir &&
    program c b == program replay.caller replay.writer &&
    (checkUnits new callerIR left).toOption.isNone &&
    (checkUnits new (callerIR ++ " ") right).toOption.isNone

#guard replace.toOption == some true

private def accepts (src : String := impl) (ev : String := proof)
    (wi : String := writer) (wp : String := evidence) (a := inputs) : Bool :=
  ((review a).bind fun r => do discard (r.verify src ev wi wp); pure ()).toOption.isSome

#guard !accepts (impl.replace "send buffer n" "send n buffer")
#guard !accepts (impl.replace "send buffer n" "send buffer capacity")
#guard !accepts (impl.replace "if rc = 0" "if rc < 0")
#guard !accepts (impl.replace "if rc = 0 then ()" "if rc = 0 then reportError 0")
#guard !accepts (impl.replace "val rc =" "val extra = Streams.Writer.send buffer n val rc =")
#guard !accepts (impl.replace "bufferFree buffer;" "")
#guard !accepts (impl.replace "if !reading then" "bufferFree buffer; if !reading then")
#guard !accepts (impl.replace "Streams.Writer.send" "Streams.Writer.wrong")
#guard !accepts (impl.replace "import Streams.Writer" "")
#guard !accepts (ev := proof.replace "Writer.drain" "Writer.send")
#guard !accepts (ev := proof.replace "Writer.drain" "Example.copy")
#guard !accepts (ev := proof.replace "collect H" "collect G")
#guard !accepts (wi := "")
#guard !accepts (wi := other)
#guard !accepts (wp := fresh)
#guard !accepts (wp := evidence.replace "collect G" "collect H")
#guard !accepts (wp := evidence.replace "drainAccounting" "descriptors")
#guard !accepts (wi := writer.replace "status := 1" "status := 0")
#guard !accepts (wi := writer.replace "reportError 0" "reportError 0; reportError 0")
#guard !accepts (wi := writer.replace "val k =" "val rc = Example.gnosis_main 0 val k =")
#guard !accepts (wi := writer.replace "val status" "val dead = bufferFree buffer val status")
#guard !accepts (a := {inputs with writerSpec := inputs.writerSpec.replace "buffer = 1" "buffer = 2"})
#guard !accepts (a := {inputs with writerSpec := inputs.writerSpec.replace "pack H" "pack G"})
#guard !accepts (a := {inputs with writerSpec := inputs.writerSpec.replace "out ++ pending" "pending ++ out"})
#guard !accepts (a := {inputs with writerSpec := inputs.writerSpec.replace "else 1" "else 0"})
#guard !accepts (a := {inputs with writerBind := inputs.writerBind.replace "i64" "i32"})

private def t := target "Streams.Writer.send"
private def parse (args : String) (targets := [t]) := ML.parseOpen targets
  ("namespace Caller import Streams.Writer fun entry (x : i32) : i32 = " ++
    "let val y = Streams.Writer.send " ++ args ++ " in y end")

#guard (parse "1 2").toOption.isSome
#guard (parse "1").toOption.isNone
#guard (parse "1 2 3").toOption.isNone
#guard (parse "x 2").toOption.isNone
#guard (parse "1 x").toOption.isNone
#guard (parse "1 2" [t,t]).toOption.isNone
#guard (parse "1 2" []).toOption.isNone
#guard (parse "1 2" >>= checkProgram).toOption.isNone

-- The verified embedded body and the actual emitted table must agree.
private def ret (n : Int32) := Stmt.return (.i32Lit n)
private def closed (f : Stmt) : Program :=
  {entry := "entry", functions := [
    .mk "entry" [] .i32 (.invoke t (.i64Lit 1) (.i64Lit 2) "y" (ret 0) (.return (.var "y"))),
    .mk t.name t.params .i32 f]}

#guard (checkProgram (closed (ret 0))).toOption.isSome
#guard (checkProgram (closed (ret 1))).toOption.isNone
#guard (Gnosis.Compiler.compileProgram (closed (ret 1))).toOption.isNone
#guard (Source.parseProgram (Source.formatProgram (closed (ret 0)))).toOption == some (closed (ret 0))

-- Two nested calls. The callee's local x must not change the caller's
-- x. Use different formal names so a missing table lookup is visible.
private def inner : Target := .mk "Inner.test" "left" "right"
private def testBody : Stmt :=
  .bind "x" (.i32Lit 17) (.ite (.binary .i64Eq (.var "left") (.i64Lit 3))
    (.return (.var "x")) (ret 1))

private def middle : Stmt :=
  .invoke inner (.var "n") (.var "buffer") "v" testBody (.return (.var "v"))

private def nested : Program :=
  {entry := "entry", functions := [
    .mk "entry" [] .i32 (.bind "x" (.i32Lit 2)
      (.invoke t (.i64Lit 1) (.i64Lit 3) "y" middle
        (.return (.binary .i32Add (.var "x") (.var "y"))))),
    .mk t.name t.params .i32 middle,
    .mk inner.name inner.params .i32 testBody]}

open Gnosis.Compiler.Dispatch in
#guard (checkProgram nested).toOption.isSome &&
  (match (Gnosis.Compiler.Dispatch.executeWithFuel (lower nested) [] {} 100 []).1 with
  | .returned (.i32 19) => true
  | _ => false)

open Gnosis.Compiler.Machine

-- Same nested calls, now on numeric frames with no embedded callee.
#guard (checked nested).toOption.isSome
#guard match execute (lower nested) [] 100 with
  | .done (.w32 19) => true
  | _ => false
#guard match execute (lower nested) [] 1 with
  | .timeout => true
  | _ => false

#guard match Blocks.Frames.execute (Blocks.lower (lower nested)) [] 100 with
  | .done (.w32 19) => true
  | _ => false
#guard match Blocks.Frames.execute (Blocks.lower (lower nested)) [] 1 with
  | .timeout => true
  | _ => false

private def rejectChange : Except String Bool := do
  let text <- checked nested
  let mutated := text.replace "add i32" "sub i32"
  return text != mutated && (compareIR (lower nested) mutated).toOption.isNone

#guard rejectChange.toOption == some true

-- Use the actual writer file. On a short write the next request starts
-- exactly at the accepted offset. A failure must report before returning.
private def replayWriter (blocks : Bool) (src : String) (cs : List Gnosis.Compiler.Machine.Event) : Option (BitVec 32) := do
  let p <- (Source.parseProgram src).toOption
  let t := if blocks then Blocks.Frames.execute (Blocks.lower (lower p)) [.w64 7, .w64 5] 100
    else execute (lower p) [.w64 7, .w64 5] 100
  let .done (.w32 result) <- t.follow cs | none
  some result

private def write (offset count : BitVec 64) (answer : Int64) : Gnosis.Compiler.Machine.Event :=
  .mk "gnosis_stream_write" [.w32 1, .w64 7, .w64 offset, .w64 count] (.w64 answer.toBitVec)

private def writerChecks (src : String) (blocks := false) : Bool :=
  let replayWriter := replayWriter blocks
  let first := write 0 5 2
  let fail := write 2 3 (-1)
  let report := Gnosis.Compiler.Machine.Event.mk "gnosis_report_error" [.w32 0] .void
  replayWriter src [first, write 2 3 3] == some 0 &&
  replayWriter src [first, fail, report] == some 1 &&
  (replayWriter src [first, fail]).isNone &&
  (replayWriter src [first, write 0 3 3]).isNone &&
  (replayWriter src [first, write 2 5 3]).isNone &&
  (replayWriter src [first, write 2 3 3, report]).isNone &&
  (replayWriter src [{first with symbol := "gnosis_stream_read"}, write 2 3 3]).isNone

#guard writerChecks writer
#guard writerChecks other
#guard writerChecks writer true
#guard writerChecks other true

end ImportedWriterTests
