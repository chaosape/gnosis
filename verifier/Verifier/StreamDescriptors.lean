import Libraries.Streams
import Verifier.SessionElimination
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

private theorem scan_cons (s : Streams.State) (c : StreamCall) (cs : Calls) :
    scan s (c :: cs) = (advance stdinCode s (descriptorEvent c)).bind (fun t => scan t cs) :=
  rfl

variable {cap off idx n : Nat} {i fd : Int32} {cs tail : Calls} {bs out pending : Data}
  {r : Result}

private theorem Protocol.Drains.descriptors (path : Protocol.Drains off bs cs tail out pending)
    (s : Streams.State) (live : s = .ready \/ exists f, s = .owned f) :
    scan s cs = scan s tail := by
  induction path using Protocol.drainInduction with
  | done => rfl
  | stop =>
    rcases live with eq | h
    . subst s; rfl
    . let .intro f eq := h
      subst s; rfl
  | step _ _ _ ih =>
    rcases live with eq | h
    . subst s; exact ih
    . let .intro f eq := h
      subst s; exact ih

private theorem Protocol.Reading.descriptors (path : Protocol.Reading cap i fd cs tail r)
    (s : Streams.State) (live : (s = .ready /\ fd = 0) \/ s = .owned (ApiCode.int32 fd)) :
    scan s cs = scan s tail := by
  have read (n : Int64) (xs : Calls) :
      scan s (receive cap fd n :: xs) = scan s xs := by
    rcases live with h | eq
    . let .intro eq z := h
      subst s fd
      simp [scan_cons, receive, descriptorEvent, advance, stdinCode]
    . subst s
      simp [scan_cons, receive, descriptorEvent, advance]
  have buffer : s = .ready \/ exists f, s = .owned f :=
    live.imp And.left (fun eq => .intro _ eq)
  induction path using Protocol.readInduction with
  | eof => rw [read]
  | error =>
    rw [read]
    rcases buffer with eq | h
    . subst s; rfl
    . let .intro f eq := h
      subst s; rfl
  | abort _ _ _ drain => rw [read, drain.descriptors s buffer]
  | more _ _ drain _ ih => rw [read, drain.descriptors s buffer, ih]

private theorem Protocol.Single.descriptors (path : Protocol.Single cap idx cs tail r) :
    scan .ready cs = scan .ready tail := by
  induction path using Protocol.inputCases with
  | stdin reads => exact reads.descriptors .ready (.inl (.intro rfl rfl))
  | missing => rfl
  | @file _ _ _ _ fd _ pos reads | @closeError _ _ _ _ fd _ pos reads =>
    have body := reads.descriptors _ (.inr rfl)
    rw [scan_cons]
    simp only [openFile, descriptorEvent, pos, ite_true, advance, Option.bind_some, body]
    simp [scan_cons, closeFile, report, descriptorEvent, advance]

private theorem Protocol.Sequence.descriptors (path : Protocol.Sequence cap idx n cs tail r) :
    scan .ready cs = scan .ready tail := by
  induction path using Protocol.inputsInduction with
  | done => rfl
  | stop input _ => exact input.descriptors
  | next input _ _ ih => exact input.descriptors.trans ih

theorem Protocol.Admitted.descriptors (path : Protocol.Admitted cap n cs r) : Descriptors cs := by
  rw [descriptors_iff]
  induction path using Protocol.sessionCases with
  | noMemory => rfl
  | stdin _ inputs | files _ inputs =>
    exact inputs.descriptors.trans rfl

theorem Session.descriptors (path : Session cap n cs r) : Descriptors cs :=
  Protocol.Admitted.descriptors path.proves

end Gnosis.Verifier.Stream.Copy
