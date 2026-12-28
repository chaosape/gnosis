namespace Gnosis.Language

/-! Shared execution data used by the API model and the test interpreter.
These are Lean data types. They do not claim that the same data types are
already encoded in SL. -/

structure Ptr where
  id : Nat
  deriving Repr, DecidableEq

def Ptr.null : Ptr := { id := 0 }

def Ptr.isNull (ptr : Ptr) : Bool := ptr.id == 0

inductive DrawResult where
  | ok (value : Int32)
  | error
  deriving Repr, DecidableEq

inductive Value where
  | unit
  | bool (value : Bool)
  | i32 (value : Int32)
  | i64 (value : Int64)
  | u32 (value : UInt32)
  | ptr (value : Ptr)
  | draw (value : DrawResult)
  | bytes (value : List UInt8)
  deriving Repr, DecidableEq

inductive Node where
  | raw
  | value (data : Int32)
  | ready (data : Int32) (next : Ptr)
  deriving Repr, DecidableEq

namespace Node

def value? : Node -> Option Int32
  | .raw => none
  | .value data => some data
  | .ready data _ => some data

def next? : Node -> Option Ptr
  | .raw | .value _ => none
  | .ready _ next => some next

end Node

inductive DrawReply where
  | ok (value : Int32)
  | failure
  deriving Repr, DecidableEq

inductive WriteReply where
  | accept (count : Nat)
  | zero
  | failure
  | overAccept (count : Nat)
  deriving Repr, DecidableEq

inductive Event where
  | rngOpen (status : Int32) (handle : Option Int32)
  | alloc (cell : Option Ptr)
  | draw (handle : Int32) (result : DrawResult)
  | storeValue (cell : Ptr) (value : Int32)
  | storeNext (cell : Ptr) (next : Ptr)
  | loadValue (cell : Ptr) (value : Int32)
  | loadNext (cell : Ptr) (next : Ptr)
  | release (cell : Ptr)
  | rngClose (handle : Int32) (status : Int32)
  | stdoutWrite (bytes : List UInt8) (returned : Int64)
  deriving Repr, DecidableEq

structure Script where
  openResult : Int32 := 42
  allocationFailures : List Nat := []
  drawReplies : List DrawReply := []
  closeResult : Int32 := 0
  writeReplies : List WriteReply := []
  deriving Repr, DecidableEq

inductive Outcome where
  | returned (value : Value)
  | failed (message : String)
  deriving Repr

structure RunResult where
  outcome : Outcome
  heap : List (Prod Nat Node)
  openRng : Option Int32
  trace : List Event
  stdout : List UInt8
  deriving Repr

end Gnosis.Language
