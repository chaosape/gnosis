import Libraries.Memory.Trace

namespace Gnosis.Libraries.Memory.Tests

private def b : Address := {id := 1}
private def c : Address := {id := 2}
private def start : Heap := [some (List.replicate 4 none)]
private def two : Heap := start ++ [some (List.replicate 6 (some 0))]
private def filled : Heap :=
  [some (initialized [10, 20, 30, 40]), some (List.replicate 6 (some 0))]

example : malloc 64 [] 4 = some (start, b) := rfl
example : read start b 1 = none := rfl
example : calloc 64 start 2 3 = some (two, c) := rfl
example : read two c 6 = some [0, 0, 0, 0, 0, 0] := rfl
example : calloc 255 [] 16 16 = none := rfl
example : calloc 255 [] 0 400 = some ([some []], b) := rfl

example : write two b [10, 20, 30, 40] = some filled := rfl
example : write two {b with offset := 3} [10, 20] = none := rfl
example : write filled {b with offset := 4} [] = some filled := rfl
example : write filled {b with offset := 5} [] = none := rfl
example : write filled {id := 0} [7] = none := rfl
example : write filled {id := 3} [7] = none := rfl
example : read filled {b with offset := 2} 2 = some [30, 40] := rfl
example : read filled {b with offset := 2} 3 = none := rfl
example : free two {b with offset := 1} = none := rfl
example : free [none] b = none := rfl

example : Patch (List.replicate 4 none) 2 [1, 2] [none, none, some 1, some 2] :=
  write_iff.mp rfl

example (out : Bytes) : Not (Patch (List.replicate 4 none) 2 [1, 2, 3] out) := by
  rw [patch_iff]
  simp

example : Not (Patch [some 7, none] 1 [5] [some 6, some 5]) := by
  rw [<- write_iff]
  decide

example (later : Heap) (trace : Changes 64 two later) :
    write later b [10, 20, 30, 40, 50] = none :=
  outside_after (h := start) (old := List.replicate 4 none) rfl (by decide)
    (.cons (.zero (p := c) (n := 2) (w := 3) rfl) trace)

private def grown : Heap :=
  [none, some (List.replicate 6 (some 0)), some [some 10, some 20, some 30, some 40, none]]

example : realloc 64 filled b 5 = some (grown, {id := 3}) := rfl
example : write grown b [7] = none := rfl
example : read grown {id := 3} 4 = some [10, 20, 30, 40] := rfl
example : read grown {id := 3} 5 = none := rfl
example : write grown {id := 3, offset := 4} [9] =
    some (grown.set 2 (some (initialized [10, 20, 30, 40, 9]))) := rfl
example : realloc 4 filled b 5 = none := rfl
example : realloc 64 filled b 2 = some
    ([none, some (List.replicate 6 (some 0)), some (initialized [10, 20])], {id := 3}) := rfl

open Allocator

private def history : List Record :=
  [(.malloc 4, .address b), (.calloc 2 3, .address c),
   (.write b [10, 20, 30, 40], .done), (.read {b with offset := 2} 2, .bytes [30, 40]),
   (.free c, .done), (.realloc b 5, .address {id := 3})]

private def finalHeap : Heap := [none, none, some [some 10, some 20, some 30, some 40, none]]

example : TraceQuery 64 [] history finalHeap := (trace_iff ..).mpr rfl
example : Not (TraceQuery 64 [] history [some [], none, finalHeap[2]]) := by
  rw [trace_iff]
  intro ok; cases ok

-- The query checks the actual reply, even for a read with no state change.
example : Not (TraceQuery 64 filled [(.read b 1, .bytes [99])] filled) := by
  rw [trace_iff]
  intro ok; cases ok

example : Not (StepQuery 64 [] (.malloc 4) start (.address c)) := by
  rw [step_iff]
  intro ok; cases ok

example : forall out, Not (Allocator.raw 64 start (.read b 1) out) :=
  (rejected ..).mp rfl
example : forall out, Not (Allocator.raw 64 filled (.free {b with offset := 1}) out) :=
  (rejected ..).mp rfl
example : forall out, Not (Allocator.raw 255 [] (.calloc 16 16) out) :=
  (rejected ..).mp rfl
example : forall out, Not (Allocator.raw 64 filled (.write {b with offset := 3} [1, 2]) out) :=
  (rejected ..).mp rfl
example : forall out, Not (Allocator.raw 64 finalHeap (.read b 0) out) :=
  (rejected ..).mp rfl
example : forall out, Not (Allocator.raw 64 finalHeap (.read {id := 3} 5) out) :=
  (rejected ..).mp rfl

end Gnosis.Libraries.Memory.Tests
