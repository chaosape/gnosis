import Libraries.Streams
import Verifier.CopyProtocol
import Verifier.ProgramEmbedding

/-! Project the exact call list used by the source execution proof onto the
descriptor protocol. No user-supplied second trace may replace it. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language
open Gnosis.Libraries
open Gnosis.Libraries.Streams (Signal advance replay)

def descriptorEvent : StreamCall -> Signal
  | .mk .newBuffer [.i64 _] (.i64 r) =>
    if r = 1 then .allocate else if r = -1 then .failure else .invalid
  | .mk .openInput [.i32 _] (.i32 fd) =>
    if 0 <= fd then .acquire (ApiCode.int32 fd) else .missing
  | .mk .read [.i32 fd, .i64 b, .i64 _] (.i64 _) =>
    if b = 1 then .read (ApiCode.int32 fd) else .invalid
  | .mk .write [.i32 fd, .i64 b, .i64 _, .i64 _] (.i64 _) =>
    if fd = 1 /\ b = 1 then .write else .invalid
  | .mk .close [.i32 fd] (.i32 _) => .close (ApiCode.int32 fd)
  | .mk .report [.i32 _] .unit => .report
  | .mk .freeBuffer [.i64 b] .unit => if b = 1 then .release else .invalid
  | _ => .invalid

def stdinCode := ApiCode.int32 0

def scan (s : Streams.State) (cs : Calls) :=
  replay stdinCode s (cs.map descriptorEvent)

def Descriptors (cs : Calls) :=
  ApiEmbedding.quoted (Streams.theory stdinCode) Streams.traceSlot
    (Streams.packet .start (cs.map descriptorEvent) .done)

theorem descriptors_iff (cs : Calls) :
    Descriptors cs <-> scan .start cs = some .done :=
  (ApiEmbedding.quoted_iff ..).trans (Streams.trace_iff ..)

end Gnosis.Verifier.Stream.Copy
