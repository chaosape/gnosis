import Verifier.StreamControl

/-! Finite choices of a sequential stream environment. Each relation
constructs the calls required of a client, including the arguments, and
threads an arbitrary suffix. None of them mention a program or evaluator. -/

namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language

abbrev Data := List UInt8

def report (i : Int32) : StreamCall := .mk .report [.i32 i] .unit
def send (off size : Nat) (r : Int64) : StreamCall :=
  .mk .write [.i32 1, .i64 1, .i64 (Int64.ofNat off), .i64 (Int64.ofNat size)] (.i64 r)
def receive (cap : Nat) (fd : Int32) (r : Int64) : StreamCall :=
  .mk .read [.i32 fd, .i64 1, .i64 (Int64.ofNat cap)] (.i64 r)
def openFile (i fd : Int32) : StreamCall := .mk .openInput [.i32 i] (.i32 fd)
def closeFile (fd code : Int32) : StreamCall := .mk .close [.i32 fd] (.i32 code)
def allocate (cap : Nat) (r : Int64) : StreamCall := .mk .newBuffer [.i64 (Int64.ofNat cap)] (.i64 r)
def release : StreamCall := .mk .freeBuffer [.i64 1] .unit

/-- Offset, remaining slice, calls, suffix, accepted data and unsent data.
A failed or zero-length write on a nonempty request stops the transfer. -/
inductive Drain : Nat -> Data -> Calls -> Calls -> Data -> Data -> Prop where
  | done (off tail) : Drain off [] tail tail [] []
  | stop {off : Nat} {bs : Data} {tail : Calls} {r : Int64} :
      bs.length > 0 -> r <= 0 ->
      Drain off bs (send off bs.length r :: report 0 :: tail) tail [] bs
  | step {off k : Nat} {bs : Data} {cs tail out pending} :
      0 < k -> k <= bs.length ->
      Drain (off+k) (bs.drop k) cs tail out pending ->
      Drain off bs (send off bs.length (Int64.ofNat k) :: cs) tail (bs.take k ++ out) pending

structure Result where
  received : Data := []
  accepted : Data := []
  pending : Data := []
  failed : Bool := false
  stopped : Bool := false

def Result.push (r : Result) (bs out : Data) : Result :=
  { r with received := bs ++ r.received, accepted := out ++ r.accepted }

def Result.thenDo (a b : Result) : Result :=
  { b.push a.received a.accepted with failed := a.failed || b.failed }

def Result.fault (r : Result) : Result := { r with failed := true }

/-- Arbitrary nonempty chunks up to capacity. EOF, input error and
failure during output are distinct terminal cases. -/
inductive Reads (cap : Nat) (i fd : Int32) : Calls -> Calls -> Result -> Prop where
  | eof (tail) : Reads cap i fd (receive cap fd 0 :: tail) tail {}
  | error (tail) : Reads cap i fd (receive cap fd (-1) :: report i :: tail) tail {failed := true}
  | abort {bs : Data} {cs tail out pending} :
      0 < bs.length -> bs.length <= cap -> Not (pending = []) ->
      Drain 0 bs cs tail out pending ->
      Reads cap i fd (receive cap fd (Int64.ofNat bs.length) :: cs) tail
        {received := bs, accepted := out, pending, failed := true, stopped := true}
  | more {bs : Data} {cs mid tail out r} :
      0 < bs.length -> bs.length <= cap -> Drain 0 bs cs mid out [] ->
      Reads cap i fd mid tail r ->
      Reads cap i fd (receive cap fd (Int64.ofNat bs.length) :: cs) tail (r.push bs out)

/-- A successful open owns a descriptor until exactly one close attempt.
Stdin is borrowed. A close error sets failure even after EOF. -/
inductive Input (cap : Nat) : Nat -> Calls -> Calls -> Result -> Prop where
  | stdin {cs tail r} : Reads cap 0 0 cs tail r -> Input cap 0 cs tail r
  | missing {i : Nat} (tail) : 0 < i ->
      Input cap i (openFile (Int32.ofNat i) (-1) :: report (Int32.ofNat i) :: tail) tail
        {failed := true}
  | file {i : Nat} {cs tail r} {fd : Int32} : 0 < i -> 0 <= fd ->
      Reads cap (Int32.ofNat i) fd cs (closeFile fd 0 :: tail) r ->
      Input cap i (openFile (Int32.ofNat i) fd :: cs) tail r
  | closeError {i : Nat} {cs tail r} {fd : Int32} : 0 < i -> 0 <= fd ->
      Reads cap (Int32.ofNat i) fd cs (closeFile fd (-1) :: report (Int32.ofNat i) :: tail) r ->
      Input cap i (openFile (Int32.ofNat i) fd :: cs) tail r.fault

inductive Inputs (cap : Nat) : Nat -> Nat -> Calls -> Calls -> Result -> Prop where
  | done (i tail) : Inputs cap i 0 tail tail {}
  | stop {i n cs tail r} : Input cap i cs tail r -> r.stopped = true ->
      Inputs cap i (n+1) cs tail r
  | next {i n cs mid tail a b} : Input cap i cs mid a -> a.stopped = false ->
      Inputs cap (i+1) n mid tail b -> Inputs cap i (n+1) cs tail (a.thenDo b)

/-- No truncating cast for the one-past-last argument or request length.
The bootstrap ABI represents errors by -1 and the first buffer by 1. -/
inductive Session (cap count : Nat) : Calls -> Result -> Prop where
  | noMemory : Session cap count [allocate cap (-1), report 0] {failed := true}
  | stdin {cs r} : count = 0 -> Inputs cap 0 1 cs [release] r ->
      Session cap count (allocate cap 1 :: cs) r
  | files {cs r} : count > 0 -> Inputs cap 1 count cs [release] r ->
      Session cap count (allocate cap 1 :: cs) r

end Gnosis.Verifier.Stream.Copy
