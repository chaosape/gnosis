import Language.Interpreter
import Language.MemoryIO
import Libraries.Memory.Trace

/-! Evidence for sequential stream transfers. Raw descriptor choices
are provided by the environment. Reads and writes share the byte heap. -/
namespace Gnosis.Verifier.Stream

open Gnosis.Language
open Gnosis.Libraries.Memory

abbrev Bytes := List UInt8

structure State where
  heap : Heap := []
  received : Bytes := []
  accepted : Bytes := []
  pending : Bytes := []
  calls : List StreamCall := []

def base : Address := { id := 1 }

def State.record (s : State) (op : StreamOp) (args : List Value) (out : Value) : State :=
  { s with calls := s.calls ++ [{ op, args, result := out }] }

def State.allocate (s : State) (cap : Nat) (h : Heap) : State :=
  { s.record .newBuffer [.i64 (Int64.ofNat cap)] (.i64 1) with heap := h }

def State.receive (s : State) (cap : Nat) (fd : Int32) (bs : Bytes) (h : Heap) : State :=
  { s.record .read [.i32 fd, .i64 1, .i64 (Int64.ofNat cap)] (.i64 (Int64.ofNat bs.length))
    with heap := h, received := s.received ++ bs, pending := bs }

def State.send (s : State) (off : Nat) (ret : Int64) (k : Nat) : State :=
  { s.record .write [.i32 1, .i64 1, .i64 (Int64.ofNat off),
      .i64 (Int64.ofNat s.pending.length)] (.i64 ret) with
    accepted := s.accepted ++ s.pending.take k, pending := s.pending.drop k }

def State.release (s : State) (h : Heap) : State :=
  { s.record .freeBuffer [.i64 1] .unit with heap := h }

/-- These observations have no byte payload. A read returning no
data may signal EOF or failure. A failed allocation issues no token. -/
inductive Control : StreamOp -> List Value -> Value -> Prop where
  | openInput (i fd) : Control .openInput [.i32 i] (.i32 fd)
  | close (fd status) : Control .close [.i32 fd] (.i32 status)
  | report (i) : Control .report [.i32 i] .unit
  | emptyRead (fd n r) : r <= 0 -> Control .read [.i32 fd, .i64 1, .i64 n] (.i64 r)
  | noMemory (size) : Control .newBuffer [.i64 size] (.i64 (-1))

/-- Each data transfer carries evidence about precisely the buffer named
by the corresponding call. No new read can overwrite unsent bytes. -/
inductive Transfer (cap : Nat) : State -> Prop where
  | start : Transfer cap {}
  | control {s op args result} : Transfer cap s -> Control op args result ->
      Transfer cap (s.record op args result)
  | alloc {s h} : Transfer cap s ->
      Allocator.StepQuery cap s.heap (.malloc cap) h (.address base) ->
      Transfer cap (s.allocate cap h)
  | input {s h bs} (fd : Int32) : Transfer cap s -> s.pending = [] ->
      Memory.Write s.heap (Memory.context s.heap) base bs h (Memory.context h) ->
      Transfer cap (s.receive cap fd bs h)
  | output {s off ret k} : Transfer cap s ->
      read s.heap {base with offset := off} s.pending.length = some s.pending ->
      acceptedPrefix s.pending ret = some k ->
      Memory.Send cap s.heap {base with offset := off} s.pending.length s.accepted ret
        (s.accepted ++ s.pending.take k) ->
      Transfer cap (s.send off ret k)
  | release {s h} : Transfer cap s ->
      Allocator.StepQuery cap s.heap (.free base) h .done ->
      Transfer cap (s.release h)

theorem Transfer.balance {cap s} (flow : Transfer cap s) :
    s.accepted ++ s.pending = s.received := by
  induction flow with
  | start => rfl
  | control _ _ ih => exact ih
  | alloc _ _ ih => exact ih
  | input _ _ empty _ ih =>
    rw [empty, List.append_nil] at ih
    simp only [State.receive, State.record, ih]
  | output _ _ _ _ ih =>
    simp only [State.send, State.record, List.append_assoc, List.take_append_drop, ih]
  | release _ _ ih => exact ih

structure Ledger (cap : Nat) where
  state : State
  valid : Transfer cap state

namespace Ledger

variable {cap : Nat}

def start (cap : Nat) : Ledger cap := {state := {}, valid := .start}

def note (l : Ledger cap) {op args result} (c : Control op args result) : Ledger cap :=
  {state := l.state.record op args result, valid := .control l.valid c}

def allocate (cap : Nat) : Ledger cap :=
  let h := [some (List.replicate cap none)]
  { state := (State.mk [] [] [] [] []).allocate cap h
    valid := .alloc .start (by
      apply (Allocator.step_iff ..).mpr
      simp [Allocator.perform, malloc, Allocator.allocated, issue, h, next, base]) }

def receive (l : Ledger cap) (fd : Int32) (bs : Bytes) : Except String (Ledger cap) := do
  if empty : l.state.pending = [] then
    match eq : write l.state.heap base bs with
    | none => throw "read exceeds live buffer"
    | some h =>
      return { state := l.state.receive cap fd bs h
               valid := .input fd l.valid empty ((Memory.write_adequate .rfl .rfl).mpr eq) }
  else throw "read would overwrite unsent bytes"

def send (l : Ledger cap) (off : Nat) (ret : Int64) : Except String (Ledger cap) := do
  let s := l.state
  if ne : (!s.pending.isEmpty) = true then
    if hit : read s.heap {base with offset := off} s.pending.length = some s.pending then
      match eq : acceptedPrefix s.pending ret with
      | none => throw "write accepted more than requested"
      | some k =>
        return { state := s.send off ret k
                 valid := .output l.valid hit eq (Memory.send_iff.mpr
                   (.intro s.pending (.intro k (.intro hit (.intro ne (.intro eq rfl)))))) }
    else throw "write does not match the initialized buffer slice"
  else throw "write with no pending bytes"

def release (l : Ledger cap) : Except String (Ledger cap) := do
  match eq : free l.state.heap base with
  | none => throw "free of a missing buffer"
  | some h =>
    return { state := l.state.release h
             valid := .release l.valid ((Allocator.step_iff ..).mpr
               (by simp [Allocator.perform, eq])) }

end Ledger
end Gnosis.Verifier.Stream
