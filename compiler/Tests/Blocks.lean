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
#guard match compiled (.invoke "undefined" (i64 0) (i64 1) 0 (.ret (.load 0))) with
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

end BlockTests
