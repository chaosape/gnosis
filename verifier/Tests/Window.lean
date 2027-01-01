import Verifier.FileInclusion

/-! Executable registry regressions. The driver supplies bytes and
external counts. It cannot supply the results of byte observations. -/
namespace Gnosis.Verifier.Stream.WindowAdapter.Tests
open Gnosis.Language Gnosis.Libraries.Memory Gnosis.Runtime.Window

def trace : List Command := [
  .refuse 4, .alloc 4, .alloc 1,
  .read 0 1 4 [0,255,14,2] 4, .write 1 1 0 4 1, .write 1 1 1 3 2,
  .read 0 1 4 [29] 1, .read 3 2 1 [9] 1, .free 2, .load 1 0]

def rejected (xs : List Command) := (execute 4 {} xs).isNone

def observed : Bool := Id.run do
  let some (cs,q) := execute 4 {} (trace ++ [.write 1 1 0 1 (-1),.free 1,.alloc 1]) | return false
  let .accepted 1 1 [] :: .received 3 2 [9] :: .received 0 1 [29] ::
      .accepted 1 1 [255,14] :: .accepted 1 1 [0] :: .received 0 1 [0,255,14,2] :: [] := q.history
    | return false
  return q.issued == 3 && (q.slots 1).isNone && (q.slots 2).isNone && (q.slots 3).isSome &&
    cs[9]? == some (Statement.IO.byte 1 0 29)

#guard observed
#guard rejected [.alloc 5]
#guard rejected [.alloc 4,.load 1 0]
#guard rejected (trace ++ [.load 1 1])
#guard rejected (trace ++ [.read 0 1 4 [] 0,.load 1 0])
#guard rejected (trace ++ [.read 0 1 4 [] (-1),.write 1 1 0 1 0])
#guard rejected (trace ++ [.read 0 1 4 [7] 2])
#guard rejected (trace ++ [.write 1 1 0 2 (-1)])
#guard rejected (trace ++ [.write 1 1 0 1 2])
#guard rejected (trace ++ [.write 1 1 0 1 (-2)])
#guard rejected (trace ++ [.write 1 1 1 1 1])
#guard rejected (trace ++ [.free 1,.alloc 4,.load 1 0])
#guard rejected (trace ++ [.free 1,.free 1])
#guard rejected (trace ++ [.load 1 (2^63)])
#guard rejected (trace ++ [.read 0 1 (2^63) [] 0])
#guard check (.mk [1,2] 1) (.mk (-1) 1 100) output == some false
#guard check (.mk [1,2] 1) (.mk 0 2 1) input == some false
#guard check (.mk [1,2] 1) (.mk 2 1 100) output == some false

end Gnosis.Verifier.Stream.WindowAdapter.Tests

namespace Gnosis.Verifier.Stream.WindowAdapter.Tests
open Gnosis.Runtime.Registry

private def removedMiddle : Bool := Id.run do
  let some (calls,s) := Linked.run 2 {} [
      .alloc 2,.alloc 1,.alloc 2,.read 0 3 2 [9,10] 2,.read 0 1 1 [42] 1,
      .free 2,.load 1 0,.load 3 1,.alloc 1] | return false
  return s.issued == 4 && s.nodes.map Prod.fst == [4,3,1] &&
    calls[6]? == some (Statement.IO.byte 1 0 42) &&
    calls[7]? == some (Statement.IO.byte 3 1 10)

#guard removedMiddle
#guard (Linked.run 4 {} (trace ++ [.free 1,.free 1])).isNone
#guard (Linked.run 4 {} (trace ++ [.free 1,.alloc 4,.load 1 0])).isNone
#guard (Linked.run 4 {} (trace ++ [.read 0 1 1 [] 0,.load 1 0])).isNone
#guard (Linked.run 4 {} (trace ++ [.write 1 1 0 1 2])).isNone
#guard (Linked.run 4 {issued := 2^63-2} [.alloc 1]).isSome
#guard (Linked.run 4 {issued := 2^63-2} [.alloc 1,.free (2^63-1),.alloc 1]).isNone
#guard allocatable 1 (sizeMax-headerSize : Nat)
#guard !allocatable 1 ((sizeMax-headerSize+1 : Nat) : Int)
#guard !allocatable 1 0
#guard !allocatable 1 (-1)

end Gnosis.Verifier.Stream.WindowAdapter.Tests

namespace Gnosis.Verifier.Stream.WindowAdapter.Tests
open Attempts

private def interrupted : List Attempt := [
  .mk (.alloc 4) false, .mk (.alloc 4) false,
  .mk (.read 0 1 4 [] (-1)) true, .mk (.read 0 1 4 [] (-1)) true,
  .mk (.read 0 1 4 [7,8,9] 3) true, .mk (.read 0 2 4 [4,5,6] 3) false,
  .mk (.write 1 1 1 2 (-1)) true]

private def resumed (c : Command) :=
  Attempts.run 4 {} none (interrupted ++ [.mk c true])

private def retriedOnce : Bool := Id.run do
  let some (events,t) := resumed (.write 1 1 1 2 1) | return false
  let [.accepted 1 1 [8],.received 0 2 [4,5,6],.received 0 1 [7,8,9]] := t.history
    | return false
  return events.length == 5

#guard retriedOnce
#guard (Attempts.run 4 {} none interrupted).isNone
#guard (resumed (.write 7 1 1 2 1)).isNone
#guard (resumed (.write 1 2 1 2 1)).isNone
#guard (resumed (.write 1 1 0 2 1)).isNone
#guard (resumed (.write 1 1 1 1 1)).isNone
#guard (resumed (.read 1 1 2 [7] 1)).isNone
#guard (resumed (.load 1 1)).isNone
#guard (Attempts.run 4 {} none [.mk (.alloc 4) false,
  .mk (.read 0 1 4 [7] (-1)) true, .mk (.read 0 1 4 [] 0) false]).isNone
#guard (Attempts.run 4 {} none [.mk (.alloc 4) false,
  .mk (.read 0 1 4 [] (-2)) true, .mk (.read 0 1 4 [] 0) false]).isNone
#guard (Attempts.run 4 {} none [.mk (.alloc 4) false, .mk (.read 0 1 4 [] 0) true]).isSome
#guard (Attempts.run 4 {} none (expand (fun i => i+2) 0 trace)).isSome
#guard (Attempts.run 4 {} none (expand (fun _ => 5) 0 (trace ++ [.free 2]))).isNone

end Gnosis.Verifier.Stream.WindowAdapter.Tests

namespace Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.Tests
open Gnosis.Language

-- The ABI erases an i32/u32 distinction. The converse theorem must
-- never use equality of their encodings to infer equal source values.
#guard Gnosis.Compiler.Machine.Word.encode (.i32 (-1)) ==
  Gnosis.Compiler.Machine.Word.encode (.u32 4294967295)
#guard arguments (.mk .read [.i32 (-1), .i64 1, .i64 2] (.i64 0))
#guard !arguments (.mk .read [.u32 4294967295, .i64 1, .i64 2] (.i64 0))
#guard release (.mk .freeBuffer [.i64 1] .unit)
#guard !release (.mk .freeBuffer [.i64 1] (.i32 0))
#guard !release (.mk .read [.i32 0, .i64 1, .i64 2] (.i64 0))

end Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.Tests
