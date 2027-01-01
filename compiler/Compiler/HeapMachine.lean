import Compiler.HeapIR

/-! Operational semantics of requests from the decoded file. The
allocator is shared with SL. Addresses and vector handles are machine
words, and only the external stream replies come from a schedule. -/
namespace Gnosis.Compiler.HeapIR
open Gnosis.Language Gnosis.Runtime.HeapABI Machine
open Gnosis.Libraries.Memory Allocator

def pack (p : Address) : Option Word :=
  if p.id < 2^31 && p.offset < 2^32 then
    some (.w64 (BitVec.ofNat 64 (p.id * 2^32 + p.offset)))
  else none

def unpackAddress (w : BitVec 64) : Address :=
  .mk (w.toNat / 2^32) (w.toNat % 2^32)

theorem roundTrip {p : Address} {v : BitVec 64} (ok : pack p = some (.w64 v)) :
    unpackAddress v = p /\ v.toNat < 2^63 := by
  cases p
  simp [pack] at ok
  rw [<- ok.2]
  simp only [unpackAddress,BitVec.toNat_ofNat,Address.mk.injEq]
  omega

structure Blob where
  capacity : Nat
  data : Array UInt8 := #[]

inductive Phase where
  | idle | active | closed
  deriving DecidableEq

structure State where
  limit : Nat
  pending : List StreamCall
  phase : Phase := .idle
  heap : Heap := []
  blobs : Array Blob := #[]
  budget : Nat := 1048576

structure Result where
  state : State
  value : Word
  log : Option Effects.Event := none

/-- Decoding can only propose a request. The transition below owns
the allocation table, lifecycle and schedule. -/
inductive Action where
  | enter (limit : Nat)
  | leave (result : Word)
  | localValue (blobs : Array Blob) (value : Word)
  | memory (op : Request) (cost : Nat) (ty : Option Ty)
  | stream (symbol : String) (args : List Word)

abbrev LocalReply := Prod (Array Blob) Word

def put (s : State) (blob : Blob) : Option LocalReply := do
  guard (s.blobs.size + 1 < 2^63)
  return (s.blobs.push blob, .w64 (.ofNat 64 (s.blobs.size+1)))

def blobAt (s : State) (id : Nat) : Option Blob := do
  guard (0 < id)
  s.blobs[id-1]?

def allocatedReply (s : State) : Reply -> Option LocalReply
  | .address p => do return (s.blobs, <- pack p)
  | .done => some (s.blobs, .void)
  | .bytes _ => none

def loadedReply (s : State) (ty : Ty) : Reply -> Option LocalReply
  | .bytes bs => do
    if ty == .bytes then return <- put s (.mk bs.length bs.toArray)
    let v <- Memory.parse ty bs
    return (s.blobs, Word.encode (Memory.erase v))
  | _ => none

def request (op : Request) (cost : Nat) (ty : Option Ty := none) : Option Action :=
  some (.memory op cost ty)

def operation (s : State) : MemoryOp -> List Word -> Option Action
  | .malloc, [.w64 n] => request (.malloc n.toNat) n.toNat
  | .calloc, [.w64 c,.w64 n] => request (.calloc c.toNat n.toNat) (c.toNat * n.toNat)
  | .realloc, [.w64 p,.w64 n] => request (.realloc (unpackAddress p) n.toNat) n.toNat
  | .free, [.w64 p] => request (.free (unpackAddress p)) 0
  | .offset, [.w64 x,.w64 n] => do
    let p := unpackAddress x
    return .localValue s.blobs (<- pack {p with offset := p.offset + n.toNat})
  | .store32, [.w64 p,.w32 v] => request (.write (unpackAddress p) (Memory.little 4 v.toNat)) 4
  | .store64, [.w64 p,.w64 v] => request (.write (unpackAddress p) (Memory.little 8 v.toNat)) 8
  | .load32, [.w64 p] => request (.read (unpackAddress p) 4) 4 (some .i32)
  | .load64, [.w64 p] => request (.read (unpackAddress p) 8) 8 (some .i64)
  | .readBytes, [.w64 p,.w64 n] =>
    request (.read (unpackAddress p) n.toNat) n.toNat (some .bytes)
  | .writeBytes, [.w64 p,.w64 i] => do
    let b <- blobAt s i.toNat
    guard (b.data.size == b.capacity)
    request (.write (unpackAddress p) b.data.toList) b.capacity
  | _,_ => none

def internal (s : State) : Service -> List Word -> Option Action
  | .enter,[.w64 n] => some (.enter n.toNat)
  | .leave,[.w64 w] => some (.leave (.w64 w))
  | .literal,[.w64 n] => do
    guard (n.toNat <= s.budget)
    let (blobs,value) <- put s {capacity := n.toNat}
    return .localValue blobs value
  | .appendByte,[.w64 i,.w32 b] => do
    guard (b.toNat < 256)
    let old <- blobAt s i.toNat
    guard (old.data.size < old.capacity)
    let data := old.data.push (UInt8.ofNat b.toNat)
    return .localValue (s.blobs.set! (i.toNat-1) {old with data}) (.w64 i)
  | .memory op,args => operation s op args
  | _,_ => none

def answer (s : State) (ty : Option Ty) (r : Reply) :=
  match ty with
  | none => allocatedReply s r
  | some t => loadedReply s t r

def transition (s : State) : Action -> Option Result
  | .enter n =>
    if s.phase == .idle && n == s.limit && s.limit <= 1048576 then
      some (.mk {s with phase := .active} .void none)
    else none
  | .leave w =>
    if s.phase == .active && s.heap.all Option.isNone then
      some (.mk {s with phase := .closed, blobs := #[]} w none)
    else none
  | .localValue blobs v =>
    if s.phase == .active then some (.mk {s with blobs} v none) else none
  | .memory op cost ty =>
    if s.phase == .active && cost <= s.budget then
      match perform s.limit s.heap op with
      | none => none
      | some (heap,r) =>
        match answer s ty r with
        | none => none
        | some (blobs,w) =>
          some (.mk {s with heap, blobs, budget := s.budget - cost} w (some (.memory (op,r))))
    else none
  | .stream sym args =>
    match s.pending with
    | [] => none
    | c :: pending =>
      let e := event c
      if s.phase == .active && e.symbol == sym && e.args == args then
        some (.mk {s with pending} e.answer (some (.service c)))
      else none

def action (s : State) (sym : String) (args : List Word) : Option Action :=
  match all.find? (fun op => op.name == sym) with
  | some op => internal s op args
  | none => some (.stream sym args)

def respond (s : State) (sym : String) (args : List Word) : Option Result :=
  (action s sym args).bind (transition s)

end Gnosis.Compiler.HeapIR
