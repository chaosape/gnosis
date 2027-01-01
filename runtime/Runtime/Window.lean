/-! The POSIX stream adapter looks up a live buffer before using these
guards. A failed test short-circuits the computation. None during a
test means an unsigned conversion or subtraction lacked its precondition.
The count limit is the platform SSIZE_MAX. -/
namespace Gnosis.Runtime.Window

structure Block where
  data : List UInt8
  valid : Nat

structure Args where
  offset : Int
  count : Int
  maxCount : Nat

inductive Test where
  | nonnegative
  | positive
  | fits
  | capacity
  | index
  | start
  | remaining

def unsigned (i : Int) : Option Nat := if i < 0 then none else some i.toNat

def Test.eval (b : Block) (a : Args) : Test -> Option Bool
  | .nonnegative => some (decide (0 <= a.offset))
  | .positive => some (decide (0 < a.count))
  | .fits => some (decide (a.count <= a.maxCount))
  | .capacity => do return (<- unsigned a.count) <= b.data.length
  | .index => do return (<- unsigned a.offset) < b.valid
  | .start => do return (<- unsigned a.offset) <= b.valid
  | .remaining => do
    let off <- unsigned a.offset
    if off > b.valid then none else return (<- unsigned a.count) <= b.valid - off

def check (b : Block) (a : Args) : List Test -> Option Bool
  | [] => some true
  | x :: xs => do
    if <- x.eval b a then check b a xs else return false

def input : List Test := [.positive,.capacity,.fits]
def load : List Test := [.nonnegative,.index]
def output : List Test := [.nonnegative,.start,.positive,.remaining,.fits]

def Test.text : Test -> String
  | .nonnegative => "offset >= 0"
  | .positive => "count > 0"
  | .fits => "count <= SSIZE_MAX"
  | .capacity => "(uint64_t)count <= b->capacity"
  | .index => "(uint64_t)offset < b->valid"
  | .start => "(uint64_t)offset <= b->valid"
  | .remaining => "(uint64_t)count <= b->valid - (size_t)offset"

def guardText (name params : String) (xs : List Test) :=
  "static int " ++ name ++ "(const struct buffer *b, " ++ params ++ ") {\n" ++
  "    return b && " ++ String.intercalate " &&\n           " (xs.map Test.text) ++ ";\n}\n"

def source :=
  "/* Generated from Runtime.Window. Included once by streams.c. */\n" ++
  guardText "can_read_buffer" "int64_t count" input ++ "\n" ++
  guardText "can_load_byte" "int64_t offset" load ++ "\n" ++
  guardText "can_write_buffer" "int64_t offset, int64_t count" output

/-- A deterministic adapter with external results supplied by a test
driver. Only the initialized prefix of a block can be observed. A valid
zero or error reply reports no bytes. None denotes a rejected request
or an impossible response from the driver. -/
def receive (b : Block) (a : Args) (payload : List UInt8) (r : Int) : Option Block := do
  if !(<- check b a input) then none
  else if payload.length <= a.count.toNat &&
      (r == (payload.length : Int) || (r == -1 && payload.isEmpty)) then
    return .mk (payload ++ b.data.drop payload.length) payload.length
  else none

def byte (b : Block) (a : Args) : Option UInt8 := do
  if <- check b a load then b.data[a.offset.toNat]? else none

def offer (b : Block) (a : Args) : Option (List UInt8) := do
  if <- check b a output then some ((b.data.drop a.offset.toNat).take a.count.toNat) else none

def send (b : Block) (a : Args) (r : Int) : Option (List UInt8) := do
  let bytes <- offer b a
  if -1 <= r && r <= a.count then return bytes.take r.toNat
  else none

end Gnosis.Runtime.Window
