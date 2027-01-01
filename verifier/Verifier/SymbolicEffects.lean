import Verifier.Symbolic
import Verifier.TransferLayout

/-! A shared lifetime discipline for one initially absent allocation.
Check the memory projection of the actual trace against SL transfers.
Every possible final heap is clear, including for different byte choices.
Output and diagnostic requests are retained in the full source trace. -/
namespace Gnosis.Verifier.Stream.Symbolic.Resource
open Gnosis.Language Gnosis.Libraries Gnosis.Libraries.Memory
open Statement.IO
open Statement.Buffers (request release)

def memory (e : StreamCall) : Bool :=
  match e.op with
  | .newBuffer | .freeBuffer | .read | .write | .bufferByte => true
  | _ => false

def Transfer (limit : Nat) (cs : Calls) (t : Device) :=
  Effects.Checks (Transfers.theory limit) Transfers.stepSlot (Channel.code {})
    (Embedded.calls (cs.filter memory)) (Embedded.calls []) (Channel.code t)

theorem transfer_iff (limit : Nat) (cs : Calls) (t : Device) :
    Transfer limit cs t <-> Api.Path (Statement.IO.Step limit) {} (cs.filter memory) t := by
  rw [Transfer, (Statement.IO.agreement limit).paths]
  simp

def Clear (s : Device) := s.heap = [] \/ s.heap = [none]

def Accounted (limit : Nat) (cs : Calls) (input : List UInt8) :=
  (exists t, Transfer limit cs t /\ received t.history = input) /\
  forall t, Transfer limit cs t -> Clear t /\ received t.history = input

-- A block supplies its own replay theorem, including the live frame
-- it returns to the surrounding code.
def Segment (limit cap : Nat) (cs : Calls) (input : List UInt8) :=
  cs.filter memory = cs /\
  (forall s t, Api.Path (Statement.IO.Step limit) s cs t ->
    received t.history = received s.history ++ input) /\
  forall s, Ready s 1 cap ->
    exists t, Api.Path (Statement.IO.Step limit) s cs t /\ Ready t 1 cap /\
      t.heap.length = s.heap.length /\ received t.history = received s.history ++ input

inductive Stage where
  | empty
  | live
  | consumed
  | retired
  deriving DecidableEq

def Frame (cap : Nat) (s : Device) : Stage -> Prop
  | .empty => s.heap = []
  | .live | .consumed => Ready s 1 cap /\ s.heap.length = 1
  | .retired => s.heap = [none]

def allocate (cap : Nat) (v : Int64) :=
  Event.call .newBuffer [.lit (.i64 (Int64.ofNat cap))] (.lit (.i64 v))

def free := Event.call .freeBuffer [.lit (.i64 1)] (.lit .unit)

def other (st : Stage) : Event -> Bool
  | .call .report [.lit (.i32 _)] (.lit .unit)
  | .call .report [.param ..] (.lit .unit)
  | .call .argByte [.param .., .lit (.i64 _)] (.lit (.i64 _)) => true
  | .call .putByte [.lit (.i32 _), .lit (.i64 b)] (.lit (.i32 r)) =>
    decide (0 <= b /\ b <= 255 /\ (r = 0 \/ r = -1))
  | .call .putInt [.lit (.i32 _), v] (.lit (.i32 r)) =>
    (match v with
     | .lit (.i64 _) => true
     | .long _ => st == .consumed || st == .retired
     | _ => false) && (r == 0 || r == -1)
  | _ => false

-- Crucially, dropping a call from the projection requires evidence.
-- An unrecognized memory request cannot be classified as output.
theorem ignore {st : Stage} {e : Event} (ok : other st e) (w : World) (t : Trace) :
    (calls w (e :: t)).filter memory = (calls w t).filter memory /\ Not (e = .block) := by
  cases e with
  | block | part | reuse | suffix => contradiction
  | call op args v =>
    cases op <;> first | contradiction | exact .intro rfl (by intro h; cases h)

inductive Safe (cap : Nat) : Stage -> Trace -> Prop where
  | done {st} : (st = .empty \/ st = .retired) -> Safe cap st []
  | admitCall {st e t} : other st e -> Safe cap st t -> Safe cap st (e :: t)
  | new {t} : Safe cap .live t -> Safe cap .empty (allocate cap 1 :: t)
  | refuse {st t} : Safe cap st t -> Safe cap st (allocate cap (-1) :: t)
  | drop {st t} : (st = .live \/ st = .consumed) -> Safe cap .retired t -> Safe cap st (free :: t)
  | use {t} : Safe cap .consumed t -> Safe cap .live (.block :: t)

def check (cap : Nat) (st : Stage) : (t : Trace) -> Except String (PLift (Safe cap st t))
  | [] =>
    if ok : st = .empty \/ st = .retired then .ok (.up (.done ok))
    else .error "live buffer on return"
  | e :: t => do
    if ok : other st e then
      let .up h <- check cap st t
      return .up (.admitCall ok h)
    if ok : e = allocate cap (-1) then
      let .up h <- check cap st t
      return .up (by subst e; exact .refuse h)
    if ok : e = allocate cap 1 /\ st = .empty then
      let .up h <- check cap .live t
      return .up (by rw [ok.1, ok.2]; exact .new h)
    if ok : e = free /\ (st = .live \/ st = .consumed) then
      let .up h <- check cap .retired t
      return .up (by rw [ok.1]; exact .drop ok.2 h)
    if ok : e = .block /\ st = .live then
      let .up h <- check cap .consumed t
      return .up (by rw [ok.1, ok.2]; exact .use h)
    throw s!"invalid resource transition {repr e}"

def data (xs : List UInt8) (t : Trace) := if t.contains .block then xs else []

variable {limit cap : Nat} {s : Device} {w : World} {xs : List UInt8} {t : Trace} {st : Stage}

private theorem start (pos : 0 < cap) (small : cap < 2^63) (room : cap <= limit)
    (empty : s.heap = []) :
    Statement.IO.Step limit s (request (Int64.ofNat cap) 1)
      {s with heap := [some (List.replicate cap none)]} := by
  refine .buffer (.alloc small (id := 1) (by decide) pos
    ((Language.Memory.transition_iff .rfl .rfl).mpr ?_))
  simp [empty, Memory.Allocator.perform, Memory.malloc, Memory.issue, Memory.next,
    Memory.Allocator.allocated, room]

private theorem finish (live : Ready s 1 cap) (size : s.heap.length = 1) :
    Statement.IO.Step limit s (release 1) {s with heap := [none]} := by
  let .intro old (.intro hit _) := live
  have heap : s.heap = [some old] := by
    let .intro x eq := List.length_eq_one_iff.mp size
    rw [eq] at hit
    simp [Memory.lookup] at hit
    rw [eq, hit]
  refine .buffer (.free (id := 1) (by decide)
    ((Language.Memory.transition_iff .rfl .rfl).mpr ?_))
  rw [heap]
  rfl

theorem Safe.noMore (h : Safe cap st t) (past : st = .consumed \/ st = .retired) :
    Not (Membership.mem t Event.block) := by
  induction h with
  | done => simp
  | @admitCall st e _ ok _ ih =>
    have ne : Not (Event.block = e) := by intro h; subst e; contradiction
    simp [ih past, ne]
  | new | use => cases past <;> contradiction
  | refuse _ ih => simp [allocate, ih past]
  | drop _ _ ih => simp [free, ih (.inr rfl)]


theorem Safe.replay (h : Safe cap st t) (pos : 0 < cap) (small : cap < 2^63)
    (room : cap <= limit) (block : Segment limit cap w.segment xs)
    (frame : Frame cap s st) :
    exists u, Api.Path (Statement.IO.Step limit) s ((calls w t).filter memory) u /\
      Clear u /\ received u.history = received s.history ++ data xs t := by
  induction h generalizing s with
  | done endAt =>
    refine .intro s (.intro (.nil _) (.intro ?_ (by simp [data])))
    rcases endAt with eq | eq
    . rw [eq] at frame; exact .inl frame
    . rw [eq] at frame; exact .inr frame
  | @admitCall st e t ok _ ih =>
    let .intro path ne := ignore ok w t
    rw [path]
    simpa [data, Ne.symm ne] using ih frame
  | new _ ih =>
    have first := start pos small room (s := s) frame
    let .intro u (.intro rest (.intro clearHeap eq)) :=
      ih (s := {s with heap := [some (List.replicate cap none)]})
        (.intro (.intro _ (.intro rfl (by simp))) rfl)
    exact .intro u (.intro (.cons first rest) (.intro clearHeap (by simpa [data, allocate] using eq)))
  | refuse _ ih =>
    let .intro u (.intro rest (.intro clearHeap eq)) := ih frame
    have first : Statement.IO.Step limit s (request (Int64.ofNat cap) (-1)) s :=
      .buffer (.refused .rfl .rfl)
    exact .intro u (.intro (.cons first rest) (.intro clearHeap (by simpa [data, allocate] using eq)))
  | drop status _ ih =>
    have live : Ready s 1 cap /\ s.heap.length = 1 := by
      rcases status with eq | eq <;> rw [eq] at frame <;> exact frame
    let .intro u (.intro rest (.intro clearHeap eq)) :=
      ih (s := {s with heap := [none]}) rfl
    exact .intro u (.intro (.cons (finish live.1 live.2) rest) (.intro clearHeap
      (by simpa [data, free] using eq)))
  | use more ih =>
    let .intro v (.intro seg (.intro live (.intro size log))) := block.2.2 s frame.1
    let .intro u (.intro rest (.intro clearHeap eq)) :=
      ih (s := v) (.intro live (size.trans frame.2))
    rw [calls, List.filter_append, block.1]
    refine .intro u (.intro (joinPath seg rest) (.intro clearHeap ?_))
    have past := more.noMore (.inl rfl)
    simpa [data, log, past] using eq

theorem Safe.observed {u : Device} (h : Safe cap st t)
    (block : Segment limit cap w.segment xs)
    (run : Api.Path (Statement.IO.Step limit) s ((calls w t).filter memory) u) :
    received u.history = received s.history ++ data xs t := by
  induction h generalizing s with
  | done =>
    cases run
    simp [data]
  | @admitCall st e t ok _ ih =>
    let .intro path ne := ignore ok w t
    rw [path] at run
    simpa [data, Ne.symm ne] using ih run
  | new _ ih | refuse _ ih | drop _ _ ih =>
    simp only [calls, allocate, free, List.filter_cons, memory, ite_true] at run
    cases run with
    | cons head tail =>
      have last := ih tail
      cases head with
      | buffer => simpa [data, allocate, free] using last
  | use more ih =>
    rw [calls, List.filter_append, block.1] at run
    let .intro mid (.intro first last) := Statement.IO.splitPath _ _ run
    have silent := more.noMore (.inl rfl)
    simpa [data, silent, block.2.1 _ _ first] using ih last

theorem Safe.accounted (h : Safe cap .empty t) (pos : 0 < cap) (small : cap < 2^63)
    (room : cap <= limit) (block : Segment limit cap w.segment xs) :
    Accounted limit (calls w t) (data xs t) := by
  let .intro u (.intro steps (.intro clearHeap log)) :=
    h.replay (w := w) pos small room block (s := {}) rfl
  refine .intro (.intro u (.intro ((transfer_iff ..).mpr steps) log)) ?_
  intro v other
  have path := (transfer_iff ..).mp other
  exact .intro (Statement.IO.clean steps path clearHeap) (h.observed block path)

end Gnosis.Verifier.Stream.Symbolic.Resource
