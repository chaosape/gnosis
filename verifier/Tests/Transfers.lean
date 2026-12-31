import Verifier.CopyCleanup
import Verifier.ScanObservation

namespace Gnosis.Verifier.Stream.Statement.IO.Tests
open Gnosis.Language Gnosis.Libraries
open Gnosis.Libraries.Memory (initialized)
open Gnosis.Language.Memory (transition_iff)

private def p : Program := {entry := "test", functions := []}
private def spare : StreamCall := .mk .report [.i32 0] .unit

private def exampleBody : Stmt :=
  .bind "b" (.stream .newBuffer [.i64Lit 4])
    (.bind "alias" (.var "b")
      (.effect (.stream .read [.i32Lit 0, .var "b", .i64Lit 4])
        (.effect (.stream .read [.i32Lit 0, .var "alias", .i64Lit 4])
          (.bind "x" (.stream .bufferByte [.var "b", .i64Lit 0])
            (.effect (.stream .write [.i32Lit 1, .var "alias", .i64Lit 0, .i64Lit 2])
              (.effect (.stream .freeBuffer [.var "b"]) (.return (.var "x"))))))))

private def allocated : Device := {heap := [some (List.replicate 4 none)]}
private def first : Device :=
  {heap := [some (initialized [1,2,3,4])], history := [.received 0 1 [1,2,3,4]]}
private def short : Device :=
  {heap := [some (initialized [65,66,3,4])], history := .received 0 1 [65,66] :: first.history}
private def sent : Device := {short with history := .accepted 1 1 [65] :: short.history}
private def closed : Device := {sent with heap := [none]}

private theorem readTwo : Step 4 first (input 0 1 4 2) short :=
  .receive (bs := [65,66]) (by decide) (by decide) (by decide)
    (.intro _ (.intro rfl (by decide))) (by decide) (.inl rfl) rfl

private theorem free : Step 4 sent (Buffers.release 1) closed :=
  .buffer (.free (id := 1) (by decide) ((transition_iff .rfl .rfl).mpr rfl))

-- Two aliases share the latest prefix. Only the accepted byte reaches
-- the output log. The diagnostic is outside the consumed prefix.
example : Runs 4 {} closed .i64 exampleBody {}
    [Buffers.request 4 1, input 0 1 4 4, input 0 1 4 2, byte 1 0 65,
      output 1 1 0 2 1, Buffers.release 1, spare] (.returned (.i64 65)) [spare] := by
  apply (path ..).mpr
  constructor
  . apply bounded.mpr
    refine .intro 16 ((atFuel (by simp [exampleBody, Supported, StreamOnly, StreamArgs]) p _).mpr ?_)
    simp only [Primitive.Success, exampleBody, evalStmt, evalExpr, evalExprList, runBind, runPure]
    rfl
  . refine .intro [Buffers.request 4 1, input 0 1 4 4, input 0 1 4 2, byte 1 0 65,
      output 1 1 0 2 1, Buffers.release 1] (.intro rfl (.cons (t := allocated) ?_
        (.cons (t := first) ?_ (.cons readTwo (.cons (t := short) ?_
          (.cons (t := sent) ?_ (.cons free (.nil _))))))))
    . exact .buffer (.alloc (n := 4) (id := 1) (by decide) (by decide) (by decide)
        ((transition_iff .rfl .rfl).mpr rfl))
    . exact .receive (bs := [1,2,3,4]) (by decide) (by decide) (by decide)
        (.intro _ (.intro rfl (by decide))) (by decide) (.inl rfl) rfl
    . exact .observe (by decide) (by decide) (.intro (by decide) (.intro rfl rfl))
    . exact .send (bs := [65,66]) (k := 1) (by decide) (by decide) (by decide) (by decide)
        (by decide) (.inl rfl) (.intro (by decide) (.intro rfl rfl))

-- Physical storage beyond the two returned bytes still contains 3.
example : Memory.read short.heap {id := 1, offset := 2} 1 = some [3] := rfl

private def stale : Stmt :=
  .effect (.stream .read [.i32Lit 0, .i64Lit 1, .i64Lit 4])
    (.return (.stream .bufferByte [.i64Lit 1, .i64Lit 2]))

example : Finishes .i64 stale {} [input 0 1 4 2, byte 1 2 3] (.returned (.i64 3)) [] := by
  apply bounded.mpr
  refine .intro 8 ((atFuel (by simp [stale, Supported, StreamOnly, StreamArgs]) p _).mpr ?_)
  simp only [Primitive.Success, stale, evalStmt, evalExpr, evalExprList, runBind, runPure]
  rfl

private theorem quiet (i : Nat) : NoRead i [] := fun _ _ _ hit => nomatch hit

example (t : Device) (z : EvalResult) :
    Not (Runs 4 first t .i64 stale {} [input 0 1 4 2, byte 1 2 3] z []) := by
  intro run
  have bad := (validByte (n := 4) (off := 2) (r := 2) (fd := 0) (v := 3)
    (before := []) (after := []) (rest := []) (by decide) (by decide) (by decide) (quiet 1) run).1
  exact (by decide : Not (2 < (2 : Int64).toInt.toNat)) bad

-- Even when only one byte is accepted, the entire offer must be valid.
example (a : Stmt) (s t : Device) (z : EvalResult) :
    Not (Runs 4 s t .i64 a {} [input 0 1 4 2, output 1 1 1 2 1] z []) := by
  intro run
  have bad := (validWrite (n := 4) (off := 1) (r := 2) (fd := 0) (out := 1) (k := 2)
    (status := 1) (before := []) (after := []) (rest := [])
    (by decide) (by decide) (by decide) (by decide) (quiet 1) run).1
  exact (by decide : Not (1+2 <= (2 : Int64).toInt.toNat)) bad

example : Step 4 short (byte 1 1 66) short :=
  (afterRead readTwo (by decide) (by decide) (by decide)).mpr (.intro rfl rfl)

example (t : Device) : Not (Step 4 short (byte 1 1 99) t) := by
  intro hit
  cases hit.byteValue (by decide) (by decide)

example (t : Device) : Not (Step 4 first (input 0 1 5 (-1)) t) := by
  intro hit
  let .intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro _ (.intro old (.intro live room))))))) := hit.read (by decide) (by decide)
  have eq : initialized [1,2,3,4] = old := Option.some.inj live
  subst old
  exact (by decide : Not (5 <= (initialized [1,2,3,4]).length)) room

private def invalidated : Device := {short with history := .received 0 1 [] :: short.history}

private theorem invalidate {r : Int64} (status : Status 0 r) :
    Step 4 short (input 0 1 4 r) invalidated :=
  .receive (bs := []) (by decide) (by decide) (by decide) (.intro _ (.intro rfl (by decide)))
    (by decide) status rfl

example : Step 4 short (input 0 1 4 0) invalidated := invalidate (.inl rfl)

example (v : UInt8) (w : Device) : Not (Step 4 invalidated (byte 1 0 v) w) :=
  noStaleByte (invalidate (r := -1) (.inr (.intro rfl rfl))) (.nil _)
    (quiet _) (by decide) (by decide) (by decide) (by decide)

example (t : Device) : Not (Step 4 short (input 0 1 4 (-2)) t) := by
  intro hit
  let .intro bs (.intro _ (.intro _ (.intro status (.intro bound _)))) := hit.read (by decide) (by decide)
  rcases status with eq | bad
  . have val := congrArg Int64.toInt eq
    rw [Int64.toInt_ofNat_of_lt (by omega)] at val
    change (-2 : Int) = _ at val
    omega
  . cases bad.2

-- A valid nonempty offer may produce no output on failure or zero progress.
example {r : Int64} (status : Status 0 r) :
    Step 4 short (output 1 1 1 1 r) {short with history := .accepted 1 1 [] :: short.history} :=
  .send (bs := [66]) (by decide) (by decide) (by decide) (by decide) (by decide)
    status (.intro (by decide) (.intro rfl rfl))

example (w : Device) (v : UInt8) : Not (Step 4 closed (byte 1 0 v) w) :=
  (noAccessAfterFree (i := 1) (n := 1) (fd := 0) (r := 1) free (.nil _)
    (by decide) (by decide) (by decide)).1

-- Reject an uninitialized byte even at the correct length.
example : Not (Memory.Channel.Chunk 4 (Object.natCode 1) (Memory.encode [none])) := by
  intro hit
  let .intro xs (.intro _ eq) := (Memory.Channel.chunk ..).mp hit
  cases xs <;> cases eq

-- Newer events on another handle and output on this handle are transparent.
example (d : Object.Data) : Memory.Channel.Latest 4 (Object.natCode 1)
    (Memory.Channel.log [.received 3 2 [9], .accepted 1 1 [4], .received 0 1 [4,5],
      .received 0 1 [6,7]]) d <-> d = Memory.Channel.data [4,5] :=
  Memory.Channel.latest ..

end Gnosis.Verifier.Stream.Statement.IO.Tests

namespace Gnosis.Verifier.Stream.Copy.Buffer.Tests
open Gnosis.Language

-- The environment accepts one byte, stops, and closes the descriptor
-- with a second error. Both diagnostics precede release.
private def calls : Calls :=
  [allocate 4 1, openFile 1 3, receive 4 3 2, send 0 2 1, send 1 1 (-1), report 0,
   closeFile 3 (-1), report 1, release]

private theorem interruptedFile : Session 4 1 calls (interrupted [65] [66]) := by
  have tail : Drain 1 [66] [send 1 1 (-1), report 0, closeFile 3 (-1), report 1, release]
      [closeFile 3 (-1), report 1, release] [] [66] := .stop (by decide) (by decide)
  have out := Drain.step (off := 0) (k := 1) (bs := [65,66]) (by decide) (by decide) tail
  have input := Reads.abort (cap := 4) (fd := 3) (i := 1) (by decide) (by decide)
    (by decide) out
  exact .files (by decide) (.stop (.closeError (i := 1) (fd := 3) (by decide) (by decide)
    input) rfl)

example : exists t, Finished 4 calls (interrupted [65] [66]) t := by
  apply replay interruptedFile (by decide) (by decide)
  intro _ off n r hit le
  simp [calls, allocate, receive, send, openFile, closeFile, report, release] at hit
  rcases hit with good | bad
  . rw [good.2] at le
    contradiction
  . exact .inr (.intro rfl bad.2)

end Gnosis.Verifier.Stream.Copy.Buffer.Tests

namespace Gnosis.Verifier.Stream.Scan.Tests
open Gnosis.Language Gnosis.Libraries
open Statement.IO

private def args : Input where
  outer := .mk [("input", .i32 0), ("buffer", .i64 1), ("capacity", .i64 2)]
  fd := 0
  handle := 1
  capacity := 2
  small := by decide
  positive := by decide
  descriptor := rfl
  buffer := rfl
  size := rfl

private def start : Device := {heap := [some [none,none]]}
private theorem live : Ready start 1 2 := .intro _ (.intro rfl (by decide))
private def script := [args.reply 2, byte 1 0 0, byte 1 1 255, args.reply 1,
  byte 1 0 255, args.reply (-1)]

private theorem schedule : Reads args script [0,255,255] true :=
  .more (bs := [0,255]) (by decide) (by decide)
    (.more (bs := [255]) (by decide) (by decide) (.error (v := -1) (by decide)))

example : exists t, Api.Path (Statement.IO.Step 2) start script t := by
  apply (schedule.possible (id := 1) rfl (by decide) live 2).mpr
  intro _ v hit bad
  simp [script, Input.reply, byte] at hit
  rcases hit with two | one | err
  . subst v; contradiction
  . subst v; contradiction
  . exact err

example (t : Device) (run : Api.Path (Statement.IO.Step 2) start script t) :
    received t.history = [0,255,255] :=
  (schedule.observed (id := 1) rfl (by decide) run).2.1

-- The older schedule admits -2. The linked API rules it out.
example : Not (exists t, Api.Path (Statement.IO.Step 2) start [args.reply (-2)] t) := by
  have trace : Reads args [args.reply (-2)] [] true := .error (by decide)
  intro hit
  have bad := (trace.possible (id := 1) rfl (by decide) live 2).mp hit
    rfl (-2) (.head _) (by decide)
  cases bad

end Gnosis.Verifier.Stream.Scan.Tests
