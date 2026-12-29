import Language.MemoryNodes
import Language.MemoryIO
import Language.MemoryAllocator

namespace Gnosis.Language.Memory.Tests
open Gnosis.Libraries.Memory

private def b : Address := { id := 1 }
private def raw : Heap := [some emptyNode]
private def payload : Heap := [some (valueNode (-2))]
private def full : Heap := [some (readyNode (-2) 77)]

example : fromValue .i32 (.i32 (-2)) = some (.i32 (-2)) := rfl
example : fromValue .u32 (.i32 (-2)) = none := rfl
example : fromValue .ptr (.ptr { id := 2 ^ 64 }) = none := rfl
example : parse .bool [2] = none := rfl
example : parse .draw [1, 7] = none := rfl
example : parse .i32 [1, 2, 3] = none := rfl
example : emit (.draw (.ok 7)) = [1, 7, 0, 0, 0] := rfl
example : emit (.i32 (-2)) = [254, 255, 255, 255] := rfl

example : inputLayout.store raw b (.i32 (-2)) = some payload := rfl
example : inputLayout.store payload {b with offset := 8} (.ptr 77) = some full := rfl
example : inputLayout.store payload {b with offset := 9} (.ptr 77) = none := rfl
example : inputLayout.load payload {b with offset := 8} .ptr 8 = none := rfl
example : inputLayout.load full {b with offset := 8} .ptr 8 = some (.ptr 77) := rfl
example : inputLayout.load full b .i32 4 = some (.i32 (-2)) := rfl
example : inputLayout.load full b .u32 4 = some (.u32 4294967294) := rfl

-- An overlapping write changes the low byte of the integer, leaving
-- the link untouched. The four padding bytes still cannot be read.
private def edited : Heap := [some (readyNode (-1) 77)]
example : Write full (context full) b [255] edited (context edited) :=
  (write_adequate .rfl .rfl).mpr rfl
example : inputLayout.load edited b .i32 4 = some (.i32 (-1)) := rfl
example : inputLayout.load edited {b with offset := 8} .ptr 8 = some (.ptr 77) := rfl
example : inputLayout.load edited {b with offset := 4} .bytes 4 = none := rfl
example (t : Heap) : Not (Write full (context full) {b with offset := 15} [1, 2] t
    (context t)) := by
  rw [write_adequate .rfl .rfl]
  intro ok
  cases ok

example : materialize [] Ptr.null [7, 2, 5] =
    some [some (readyNode 7 0), some (readyNode 2 1), some (readyNode 5 2)] := rfl

example : Backs (Chain.result .initial Ptr.null [7, 2, 5]).1
    [some (readyNode 7 0), some (readyNode 2 1), some (readyNode 5 2)] := by
  let .intro t (.intro result (.intro back _)) :=
    chainBytes [7, 2, 5] (by decide)
  have eq : some [some (readyNode 7 0), some (readyNode 2 1), some (readyNode 5 2)] =
      some t := result
  cases eq
  exact back

private def buffer : Heap := [some (initialized [90, 65, 66, 67])]
private def middle : Address := {id := 1, offset := 1}

example : Path 4 [] (context [])
    [(.malloc 4, .address b), (.write b [90, 65, 66, 67], .done),
      (.read middle 3, .bytes [65, 66, 67])] buffer (context buffer) :=
  (path_iff .rfl .rfl).mpr ((Allocator.trace_iff ..).mpr rfl)

-- The request names an interior pointer. Only the accepted bytes enter
-- the stream history. The entire requested buffer stays in the frame proof.
example : Send 4 buffer middle 3 [33] 2 [33, 65, 66] :=
  send_iff.mpr (.intro [65, 66, 67] (.intro 2 (.intro rfl (.intro rfl (.intro rfl rfl)))))

example : Send 4 buffer middle 3 [33] (-1) [33] :=
  send_iff.mpr (.intro [65, 66, 67] (.intro 0 (.intro rfl (.intro rfl (.intro rfl rfl)))))

example : Send 64 payload b 4 [] 4 [254, 255, 255, 255] :=
  by
    have size : (inputLayout.emit (.i32 (-2))).length = 4 := rfl
    have law := send_store inputLayout (.i32 (-2)) (h := raw) (p := b) (t := payload)
      (limit := 64) (before := []) (ret := 4) (after := [254, 255, 255, 255]) rfl
    rw [size] at law
    exact law.mpr (.intro rfl (.intro 4 (.intro rfl rfl)))

example : Not (Send 4 buffer middle 4 [] 1 [65]) := unreadable rfl
example : Not (Send 4 [none] b 1 [] 1 [0]) := unreadable rfl
example : Not (Send 4 [some [none]] b 1 [] (-1) []) := unreadable rfl

example : Not (Send 4 buffer middle 3 [] 2 [65, 66, 67]) := by
  rw [send_iff]
  intro ok
  let .intro bs (.intro k (.intro load (.intro _ (.intro accepted eq)))) := ok
  have same : some [65, 66, 67] = some bs := load
  cases same
  have count : some 2 = some k := accepted
  cases count
  cases eq

end Gnosis.Language.Memory.Tests
