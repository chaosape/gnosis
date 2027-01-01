import Compiler.IRAgreement
import Compiler.ScalarFrame
import Compiler.NamedSafety
import Compiler.BlockAgreement
import Compiler.BlockValidation
import Compiler.Frames

namespace BlockTests
open Gnosis.Compiler.Machine

private def code (c : Cmd) : Code := .mk "entry" [.mk "entry" [] .i32 c]
private def i32 (n : BitVec 32) := Term.lit .i32 (.w32 n)
private def i64 (n : BitVec 64) := Term.lit .i64 (.w64 n)

private def compiled (c : Cmd) (fuel := 40) :=
  Blocks.Frames.execute (Blocks.lower (code c)) [] fuel

-- Early return skips both an invalid load and the loop's exit path.
private def loop (early : Bool) : Cmd :=
  .set 0 (i32 3) (.seq
    (.loop (.un .i32SgtZero (.load 0))
      (.seq (.put 0 (.bin .i32Sub (.load 0) (i32 1)))
        (if early then .cond (.un .i32EqZero (.bin .i32Sub (.load 0) (i32 1)))
          (.seq (.ret (i32 9)) .trap) (.discard (i32 0))
        else .discard (i32 0)))
      (if early then .ret (.load 4) else .discard (i32 0)))
    (.ret (.load 0)))

#guard match compiled (loop true) with | .done (.w32 9) => true | _ => false
#guard match compiled (loop false) with | .done (.w32 0) => true | _ => false
#guard match compiled (loop false) 2 with | .timeout => true | _ => false

-- The inner request's reply and the saved left operand are both needed.
private def external := compiled (.ret (.call .putByte
  [.bin .i32Add (i32 0xffffffff) (i32 2), .call .argByte [i32 2, i64 3]]))
private def read : Event := .mk "gnosis_arg_byte" [.w32 2, .w64 3] (.w64 65)
private def write : Event := .mk "gnosis_stream_put_byte" [.w32 1, .w64 65] (.w32 0)
#guard match external.follow [read,write] with | some (.done (.w32 0)) => true | _ => false
#guard (external.follow [write,read]).isNone
#guard (external.follow [{read with answer := .w64 66},write]).isNone

-- The later write reserves a cell but never initializes it before the load.
#guard match compiled (.seq (.ret (.load 0)) (.put 0 (i32 4))) with
  | .fault => true | _ => false
#guard match compiled (.invoke (.mk "undefined" true) (i64 0) (i64 1) 0 (.ret (.load 0))) with
  | .fault => true | _ => false

open Gnosis.Compiler.Machine.Blocks
private def broken (b : Block) : Bool :=
  match Frames.execute (.mk "f" [("f",[b])]) [] 4 with
  | .fault => true
  | _ => false
#guard broken (.mk [] (.jump (some 1)))
#guard broken (.mk [.un .i32EqZero 0] (.ret 0))
#guard broken (.mk [.load 0] (.ret 0))
#guard Frames.bytes 4 0x80ff0201 == [1,2,255,128]
#guard Frames.bytes 8 0x0102030405060708 == [8,7,6,5,4,3,2,1]
#guard (Frames.decode (.scalar [2])).isNone
#guard (Frames.decode (.scalar [1,2,3])).isNone
#guard Frames.view (Frames.fresh [] [.w32 9, .ptr 12]) 1 == some (.w32 9)
#guard Frames.view (Frames.fresh [] [.w32 9, .ptr 12]) 0 == some (.ptr 12)

-- Native names only for non-void results. A literal can be the whole expression.
private def prints (e : Term) (lines : List String) (value : String) (next : Nat) : Bool :=
  match (renderTerm [.mk .i32 "%p0"] e).run {nextTemp := 7} with
  | .error _ => false
  | .ok (v, s) => s.bodyRev.reverse == lines && s.nextTemp == next && v.value == value

#guard prints (i32 0xffffffff) [] "-1" 7
#guard prints (.un .i32ToI64 (.load 0))
  ["  %t7 = load i32, ptr %p0", "  %t8 = sext i32 %t7 to i64"] "%t8" 9
#guard prints (.call .freeBuffer [i64 9]) ["  call void @gnosis_buffer_free(i64 9)"] "" 7
#guard prints (.call .putByte [i32 1, .call .argByte [i32 2, i64 3]])
  ["  %t7 = call i64 @gnosis_arg_byte(i32 2, i64 3)",
   "  %t8 = call i32 @gnosis_stream_put_byte(i32 1, i64 %t7)"] "%t8" 9
#guard (Scalar.compile [] 0 (.load 0)).isNone
#guard (Scalar.compile [] 0 (.un .i32ToI64 (i64 0))).isNone
#guard (Scalar.compile [] 0 (.bin .i64Add (i64 0) (i32 0))).isNone
#guard (Scalar.compile [] 0 (.lit .i32 (.w64 1))).isNone
#guard (Scalar.compile [] 0 (.call .putByte [i32 1])).isNone
#guard (Scalar.compile [] 0 (.call .close [i64 8])).isNone
#guard !Scalar.distinct [.mk .i32 "%a", .mk .i64 "%a"]
#guard Scalar.distinct [.mk .i32 "%a", .mk .i64 "%b"]

private def named : Trace Word :=
  match Scalar.compile [] 7 (.call .putByte [i32 1, .call .argByte [i32 2, i64 3]]) with
  | none => .fault
  | some out => Scalar.run (fun _ => none) out.code (fun _ => none)
      (fun bank => .read (out.result.read bank))

#guard match named.follow [read, {write with answer := .w32 0xffffffff}] with
  | some (.done (.w32 0xffffffff)) => true
  | _ => false
#guard (named.follow [write, read]).isNone

private def selected (p : Code) (fuel := 40) :=
  match Named.build p with
  | .ok img => Named.execute img.code [] fuel
  | .error _ => Trace.fault

private def helper : Proc := .mk "f" [("arg",.i32)] .i32
  (.set 1 (i32 44) (.ret (.bin .i32Sub (.load 1) (.load 0))))

private def caller : Code := .mk "entry" [
  .mk "entry" [] .i32 (.set 0 (i32 2)
    (.invoke (.mk "f" false) (.load 0) (.lit .unit .void) 1
      (.ret (.bin .i32Add (.load 1) (.load 0))))), helper]

#guard (render caller).toOption.isSome
#guard match selected caller with | .done (.w32 44) => true | _ => false
#guard match selected caller 1 with | .timeout => true | _ => false
#guard match selected (code (loop false)) with | .done (.w32 0) => true | _ => false
#guard match selected (code (.loop (.lit .bool (.bit 1)) (.ret (i32 9)) (.ret (i32 1)))) with
  | .done (.w32 9) => true
  | _ => false
#guard (render (code (.set 1 (i32 5) (.ret (.load 0))))).toOption.isNone
#guard (render (code (.cond (i32 1) (.ret (i32 1)) (.ret (i32 0))))).toOption.isNone

-- An unreachable call or a wrong signature still invalidates the
-- selected module. A function may never fall off the end.
#guard (render (code (.discard (i32 1)))).toOption.isNone
#guard (render (code (.ret (i64 1)))).toOption.isNone
#guard (render (code (.seq (.ret (i32 0))
  (.invoke (.mk "gone" true) (i64 1) (i64 2) 0 (.ret (.load 0)))))).toOption.isNone
#guard (render {caller with table := caller.table.take 1 ++
  [{helper with params := [("arg",.u32)]}]}).toOption.isNone

private def flatRun (p : Code) (fuel := 40) :=
  match Named.build p with
  | .ok img => Named.Flat.execute img.code [] fuel
  | .error _ => Trace.fault

#guard match flatRun caller with | .done (.w32 44) => true | _ => false
#guard match flatRun caller 1 with | .timeout => true | _ => false
#guard match flatRun (code (loop false)) with | .done (.w32 0) => true | _ => false
#guard match flatRun (code (.loop (.lit .bool (.bit 1)) (.ret (i32 9)) (.ret (i32 1)))) with
  | .done (.w32 9) => true
  | _ => false

-- The first read must survive the second. The callee discards one
-- result, returns the next, and the caller still needs its old slot.
private def relay : Code := .mk "entry" [
  .mk "entry" [] .i32 (.set 0 (i32 10)
    (.invoke (.mk "relay" true) (.call .argByte [i32 2,i64 3])
      (.call .argByte [i32 4,i64 5]) 1
      (.ret (.bin .i32Add (.load 1) (.load 0))))),
  .mk "relay" [("a",.i64),("b",.i64)] .i32
    (.seq (.discard (.call .putByte [i32 1,.load 1]))
      (.ret (.call .putByte [i32 1,.load 0])))]
private def second : Event := .mk "gnosis_arg_byte" [.w32 4,.w64 5] (.w64 90)
private def failed : Event := .mk "gnosis_stream_put_byte" [.w32 1,.w64 90] (.w32 0xffffffff)
#guard (render relay).toOption.isSome
#guard match (flatRun relay).follow [read,second,write,failed] with
  | some (.done (.w32 9)) => true | _ => false
#guard ((flatRun relay).follow [read,second,failed,write]).isNone
#guard ((flatRun relay).follow [read,second,failed]).isNone
#guard match (flatRun relay 2).follow [read,second] with
  | some .timeout => true | _ => false

end BlockTests

namespace BlockTests.FlatChecks
open Gnosis.Compiler.Machine Gnosis.Compiler.Machine.Named.Flat

private def r : Line := .ret (.lit .i32 (.w32 0))
private def branch : Line := .branch (.lit .bool (.bit 1)) 0 1
private def good : Fragment :=
  .mk [.mk .i32 "%p0"] [branch,.label 0,.jump 1,.label 1,.store (.mk .i32 "%p0") (.lit .i32 (.w32 2)),r] 2

#guard good.valid
#guard !(Fragment.valid {good with lines := [branch,.label 0,r]})
#guard !(Fragment.valid {good with lines := [.jump 0,.label 0,.jump 0,.label 0,r]})
#guard !(Fragment.valid {good with lines := [.jump 0,.label 0]})
#guard !(Fragment.valid {good with lines := [.jump 0,r,.label 0,r]})
#guard !(Fragment.valid {good with lines := [.label 0,r]})
#guard !(Fragment.valid {good with locals := []})
#guard !(Fragment.valid {good with locals := [.mk .i64 "%p0"]})
#guard !(Fragment.valid {good with locals := good.locals ++ good.locals})
#guard !(Fragment.valid {good with lines := [.scalar (.mk (.temp 0) (.load (.mk .i32 "%p1"))),r]})

private def bad : Boundary := fun _ _ _ => .fault
private def resume (x : Fragment) (frame : Blocks.Frames.Bank) : Continue := fun suffix =>
  segment x frame (fun _ => .fault) bad suffix (fun _ => none)

-- Exercise both actual suffixes of a conditional, including a computed
-- guard that reads one of the physical local slots.
private def runBranch (b : BitVec 1) : Trace Word :=
  let localCell : Gnosis.Compiler.Local := .mk .bool "%t0"
  let instructions : List Line := [
    .scalar (.mk (.temp 1) (.load localCell)),
    .branch (.reg .bool (.temp 1)) 3 5,
    .label 3,.ret (.lit .i32 (.w32 27)),
    .label 5,.ret (.lit .i32 (.w32 12))]
  let x : Fragment := .mk [localCell] instructions 6
  let frame := Blocks.Frames.set (Storage.empty x) 0 (.bit b)
  segment x frame (resume x frame) bad instructions (fun _ => none)

#guard match runBranch 1 with | .done (.w32 27) => true | _ => false
#guard match runBranch 0 with | .done (.w32 12) => true | _ => false

private def update : Trace Word :=
  let cell : Gnosis.Compiler.Local := .mk .i64 "%t0"
  let x : Fragment := .mk [cell] [
    .store cell (.lit .i64 (.w64 19)),
    .scalar (.mk (.temp 1) (.load cell)), .ret (.reg .i64 (.temp 1))] 0
  segment x (Storage.empty x) (fun _ => .fault)
    (storing x (Storage.empty x) (resume x) bad) x.lines (fun _ => none)

#guard match update with | .done (.w64 19) => true | _ => false

private def entryCase : Bool := Id.run do
  let f : Named.Function := .mk "add" [("a",.i64),("b",.i64)] .i32
    (.ret (.mk 0 [] 0 (.lit .i32 (.w32 0))))
  let some frame := entry f [.w64 9,.w64 11] | return false
  let mem := localMemory (plan f) frame
  return mem "%p0" == some (.w64 9) && mem "%p1" == some (.w64 11) &&
    mem "%rng.scratch" == some (.w32 0) && (entry f [.w64 9]).isNone
#guard entryCase

private def arguments : Trace Word :=
  let cell : Gnosis.Compiler.Local := .mk .i32 "%t3"
  let x : Fragment := .mk [cell] [
    .scalar (.mk (.temp 0) (.call .argByte [.lit .i32 (.w32 2),.lit .i64 (.w64 3)])),
    .scalar (.mk (.temp 1) (.call .argByte [.lit .i32 (.w32 4),.lit .i64 (.w64 5)])),
    .invoke (.mk "compare" true) (.reg .i64 (.temp 0)) (.reg .i64 (.temp 1)) 2,
    .store cell (.reg .i32 (.temp 2)),
    .scalar (.mk (.temp 4) (.load cell)),.ret (.reg .i32 (.temp 4))] 0
  let call : Call := fun _ a b ret =>
    if a == .w64 65 && b == .w64 90 then ret (.w32 7) else .fault
  segment x (Storage.empty x) (fun _ => .fault)
    (calling x (Storage.empty x) call (resume x) bad) x.lines (fun _ => none)

#guard match arguments.follow [
    .mk "gnosis_arg_byte" [.w32 2,.w64 3] (.w64 65),
    .mk "gnosis_arg_byte" [.w32 4,.w64 5] (.w64 90)] with
  | some (.done (.w32 7)) => true
  | _ => false

end BlockTests.FlatChecks

namespace BlockTests.Text
open Gnosis.Compiler Gnosis.Compiler.Machine

private def exampleIR := moduleHeader ++ String.intercalate "\n" [
  "define i32 @\"9check'\"(i32 %arg.0) {",
  "entry:",
  "  %rng.scratch = alloca i32",
  "  %p0 = alloca i32",
  "  store i32 0, ptr %rng.scratch",
  "  store i32 %arg.0, ptr %p0",
  "  %t0 = load i32, ptr %p0",
  "  %t1 = add i32 %t0, 1",
  "  %t2 = icmp eq i32 %t1, 0",
  "  br i1 %t2, label %L7, label %L8",
  "L7:",
  "  ret i32 17",
  "L8:",
  "  ret i32 -1",
  "}", ""]

private def status (text : String) (n : BitVec 32) :=
  match IR.run text "9check'" [.w32 n] 5 with
  | some (.done (.w32 v)) => some v
  | _ => none

#guard status exampleIR 0xffffffff == some 17
#guard status exampleIR 0 == some 0xffffffff
#guard status (exampleIR.replace "add i32" "sub i32") 1 == some 17
#guard status (exampleIR.replace "add i32" "sub i32") 0xffffffff == some 0xffffffff
#guard IR.Reader.atom .i32 "4294967295" == some (.imm (.w32 0xffffffff))
#guard IR.Reader.atom .i64 "-9223372036854775808" == some (.imm (.w64 (2^63)))
#guard (IR.Reader.atom .i64 "-9223372036854775809").isNone
#guard (IR.Reader.atom .i32 "4294967296").isNone
#guard (IR.Reader.atom .ptr "7").isNone
#guard (IR.Reader.line ["call","void","@gnosis_buffer_free","(","i32","0",")"]).isNone

private def rejects (before after : String) : Bool :=
  (IR.decode (exampleIR.replace before after)).isNone

#guard rejects "declare i64 @gnosis_stream_read" "declare i32 @gnosis_stream_read"
#guard rejects "i32 %t0, 1" "i32 %t1, 1"
#guard rejects "add i32" "add nsw i32"
#guard rejects "add i32" "add i64"
#guard rejects "%t1 =" "%t0 ="
#guard rejects "%p0" "%t0"
#guard rejects "L7:" "L8:"
#guard rejects "label %L7" "label %L9"
#guard rejects "ret i32 17" "ret i32 %t1"
#guard rejects "ret i32 17" "ret i64 17"
#guard rejects "ret i32 17" "ret i32 poison"
#guard rejects "ret i32 17" "ret i32 undef"
#guard rejects "load i32" "load i64"
#guard rejects "entry:" "wrong:"
#guard rejects "9check'" "gnosis_buffer_new"

end BlockTests.Text
