import Verifier.RegistryLifetime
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

namespace Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Tests
open Gnosis.Runtime.Registry

-- Deliberately use addresses in a different order from token issuance.
private def layout : Layout
  | 1 => 256
  | 2 => 64
  | _ => 512

private def nodes : Chain := [(3,freshBlock 4),(2,freshBlock 2),(1,freshBlock 1)]
private def cells := encode layout none 0 nodes

private def remove (i : Nat) (m : Store) : Store :=
  match find m i 3 none with
  | some u => u.commit m
  | none => m

#guard remove 3 cells none == some (0,64)
#guard remove 3 cells (some 512) == none
#guard remove 2 cells (some 512) == some (3,256)
#guard remove 2 cells (some 64) == none
#guard remove 2 cells (some 256) == some (1,0)
#guard remove 1 cells (some 64) == some (2,0)
#guard remove 1 cells (some 256) == none
#guard (find (remove 2 cells) 2 3 none).isNone
#guard (find cells 1 2 none).isNone
#guard remove 1 (remove 3 (remove 2 cells)) none == some (0,0)

-- Test actual offsets, byte order and the different size of the
-- head object. A short object may contain both words but is invalid.
#guard Bytes.load none [0,1,0,0,0,0,0,0] == some (0,256)
#guard Bytes.load none (List.replicate 7 0) == none
#guard Bytes.load (some 64) (List.replicate 55 0) == none
#guard Bytes.load (some 64) ([0,2,0,0,0,0,0,0,3,1] ++ List.replicate 46 0) == some (259,512)

private def image : Bytes.Image := fun loc =>
  if loc = some 512 then (Bytes.initial layout nodes loc).map (fun bs => bs ++ [37,0,255])
  else Bytes.initial layout nodes loc

private def bytesTest : Bool := Id.run do
  let some (u,out) := Bytes.release image 2 3 | return false
  let some predecessor := out (some 512) | return false
  let some (_,last) := Bytes.release out 3 2 | return false
  return u.link == some 512 && u.victim == 64 && (out (some 64)).isNone &&
    predecessor.take 8 == [0,1,0,0,0,0,0,0] && predecessor.drop 56 == [37,0,255] &&
    Bytes.inspect out (some 512) == some (3,256) && out (some 256) == image (some 256) &&
    (Bytes.release out 2 10).isNone && last none == some [0,1,0,0,0,0,0,0] &&
    (Bytes.release last 1 1).isSome

#guard bytesTest

private def reuseTest : Bool := Id.run do
  let some image1 := Bytes.install (Bytes.initial layout []) 256 1 | return false
  let some image2 := Bytes.install image1 64 2 | return false
  let some (_,retired) := Bytes.release image2 1 2 | return false
  let some image3 := Bytes.install retired 256 3 | return false
  return (Bytes.release image3 1 2).isNone && Bytes.inspect image3 (some 256) == some (3,64) &&
    Bytes.inspect image3 (some 64) == some (2,0)

#guard reuseTest

-- A null head can hide an orphan. Reachability accepts this empty
-- chain, while the lifetime invariant excludes the additional header.
private def orphan : Bytes.Image := fun j =>
  if j = some 256 then some (Bytes.pack j (1,0)) else Bytes.initial layout [] j

example : Models layout (Bytes.inspect orphan) none 0 [] := by rfl

example : Not (Bytes.Owned layout {} orphan) := by
  intro owned
  let .intro _ (.intro _ (.intro hit _)) := owned.live 256 (by simp [orphan])
  cases hit

open Gnosis.Runtime.Registry.Unlink

private def cTest : Bool := Id.run do
  let .ok post := Bytes.C.run body image 2 3 | return false
  let .error .abort := Bytes.C.run body post 2 3 | return false
  let .error .timeout := Bytes.C.run body image 2 1 | return false
  let .error .fault := Bytes.C.run body (fun _ => some [0]) 1 1 | return false
  let .error .fault := Bytes.C.run [.walk condition,.requireLink,.save,.retire,.replace] image 2 3
    | return false
  let empty := Bytes.initial layout []
  let .error .abort := Bytes.C.run body empty 1 1 | return false
  let .error .fault := Bytes.C.run [.walk (.both .different .present)] empty 1 1 | return false
  return Bytes.inspect post (some 512) == some (3,256) && (post (some 64)).isNone
#guard cTest

end Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Tests
