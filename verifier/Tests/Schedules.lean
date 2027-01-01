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
