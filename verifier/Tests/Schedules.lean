import Verifier.SharedContext
import Verifier.ServiceContext
import Verifier.ServiceInclusion

namespace Gnosis.Verifier.Stream.Schedule.Tests
open Gnosis.Language

def accepted (cs : Calls) : Bool :=
  match check 2 cs with
  | .ok _ => true
  | .error _ => false

def reserve (id : Int64) : StreamCall := .mk .newBuffer [.i64 2] (.i64 id)
def release (id : Int64) : StreamCall := .mk .freeBuffer [.i64 id] .unit
def read (fd : Int32) (n : Int64) : StreamCall := .mk .read [.i32 fd,.i64 1,.i64 2] (.i64 n)
def load (n : Int64) : StreamCall := .mk .bufferByte [.i64 1,.i64 0] (.i64 n)
def send (n : Int64) : StreamCall := .mk .write [.i32 1,.i64 1,.i64 0,.i64 n] (.i64 n)
def acquire : StreamCall := .mk .openInput [.i32 1] (.i32 5)
def close : StreamCall := .mk .close [.i32 5] (.i32 (-1))
def select : StreamCall := .mk .selectInputs [.i32 2] (.i32 1)

#guard accepted [select,acquire,reserve 1,read 5 1,load 255,load 255,send 1,close,release 1]
#guard accepted [acquire,close,acquire,close]
#guard accepted [reserve 1,reserve 2,release 1,release 2]
#guard !accepted [release 1]
#guard !accepted [reserve 1]
#guard !accepted [reserve 1,release 1,release 1]
#guard !accepted [reserve 1,release 1,reserve 1,release 1]
#guard !accepted [reserve 2,release 2]
#guard !accepted [reserve 1,read 0 3,release 1]
#guard !accepted [reserve 1,read 0 1,send 2,release 1]
#guard !accepted [reserve 1,read 0 1,load 255,load 0,release 1]
#guard !accepted [reserve 1,read 0 1,read 0 0,load 0,release 1]
#guard !accepted [acquire,acquire,close]
#guard !accepted [acquire,close,close]
#guard !accepted [acquire]
#guard !accepted [acquire,close,reserve 1,read 5 1,release 1]
#guard !accepted [select,select]
#guard !accepted [.mk .selectInputs [.i32 2] (.i32 2)]
#guard !accepted [.mk .putByte [.i32 1,.i64 256] (.i32 0)]
#guard !accepted [.mk .putInt [.i32 1,.i64 7] (.i32 1)]

end Gnosis.Verifier.Stream.Schedule.Tests

namespace Gnosis.Verifier.Stream.Schedule.Tests
open Gnosis.Libraries.Api.Shares WindowAdapter

private def loaded : State :=
  .mk {count := 0} {issued := 1, nodes := [(1,.mk [42] 1)]} []

private def firstReader := portion (whole Bool (own loaded)) (takeBuffer 1)
private def otherReader := portion (whole Bool (own loaded)) (fun k => !takeBuffer 1 k)

example : Join firstReader otherReader (whole Bool (own loaded)) := partition _ _
example : Observes firstReader 1 0 42 := by
  exact .intro (.mk [42] 1) (.intro (.intro true rfl) rfl)
example : Observes otherReader 1 0 42 := by
  exact .intro (.mk [42] 1) (.intro (.intro false rfl) rfl)
example : Not (Observes otherReader 1 0 43) := by
  intro wrong
  have correct : Observes firstReader 1 0 42 :=
    .intro (.mk [42] 1) (.intro (.intro true rfl) rfl)
  have split : Join firstReader otherReader (whole Bool (own loaded)) := partition _ _
  exact (by decide : Not ((42 : UInt8) = 43)) (agreeByte split correct wrong)
example {z : Shared Bool} : Not (Join firstReader firstReader z) :=
  noCopy (k := Key.buffer 1) (v := Fact.buffer (.mk [42] 1)) (.intro true rfl)

end Gnosis.Verifier.Stream.Schedule.Tests

namespace Gnosis.Verifier.Stream.Schedule.Tests
open Gnosis.Prover.Reasoning

-- Projecting the interpretation of an implication directly would be
-- unsound. Adding an impossible condition to the premise makes this
-- formula true, even though the original interpretation refutes it.
private def negative : Form := .arrow (.atom 0) .bottom

example : negative.holds (fun _ => True /\ False) :=
  fun h => h.2

example : Not (negative.holds (fun _ => True)) :=
  fun h => h trivial

#guard !Ground.atomic [("negative",negative)]
#guard Ground.atomic [("first",.atom 0),("second",.atom 1)]

-- The schedule device conformance theorem includes exact restoration
-- even when releasing a non-head allocation first.
example : Restored [reserve 1,reserve 2,release 1,release 2] := by
  have accepted : (check 2 [reserve 1,reserve 2,release 1,release 2]).toOption.isSome = true := by
    decide
  cases pass : check 2 [reserve 1,reserve 2,release 1,release 2] with
  | ok valid => exact restored pass
  | error _ => rw [pass] at accepted; contradiction

end Gnosis.Verifier.Stream.Schedule.Tests
