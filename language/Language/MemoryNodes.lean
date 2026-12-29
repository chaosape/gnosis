import Language.MemorySteps
import Language.ProgramCells

namespace Gnosis.Language.Memory

open Gnosis.Libraries.Memory

open ProgramMachine

/- A checked abstract layout for the current two-field example. An
identity is encoded as an unsigned word, with no assumption that this
is the bit pattern of a native address. Padding stays uninitialized. -/
def emptyNode : Bytes := List.replicate 16 none
def valueNode (x : Int32) : Bytes := initialized (word x) ++ List.replicate 12 none
def readyNode (x : Int32) (q : UInt64) : Bytes :=
  initialized (word x) ++ List.replicate 4 none ++ initialized (wide q)

inductive Image : Node -> Bytes -> Prop where
  | raw : Image .raw emptyNode
  | value (x) : Image (.value x) (valueNode x)
  | ready (x q) : Image (.ready x {id := q.toNat}) (readyNode x q)

theorem image_size {v bytes} (ok : Image v bytes) : bytes.length = 16 := by
  cases ok <;> simp [emptyNode, valueNode, readyNode, initialized, word, wide, little_length]

theorem valuePatch (x : Int32) :
    Patch emptyNode 0 (emit (.i32 x)) (valueNode x) := by
  apply write_iff.mp
  rfl

theorem linkPatch (x : Int32) (q : UInt64) :
    Patch (valueNode x) 8 (emit (.ptr q)) (readyNode x q) := by
  apply write_iff.mp
  rfl

theorem readyFields (x : Int32) (q : UInt64) :
    readBytes (readyNode x q) 0 4 = some (word x) /\
    readBytes (readyNode x q) 8 8 = some (wide q) /\
    readBytes (readyNode x q) 4 4 = none := by
  exact .intro rfl (.intro rfl rfl)

/-- The new allocation and its two typed stores. Each intermediate heap
is observable, including the interval in which only the value is set. -/
theorem initializeNode (h : Heap) (x : Int32) (q : UInt64) :
    let p := next h
    let link : Address := {p with offset := 8}
    let a := (issue h emptyNode).1
    let b := (issue h (valueNode x)).1
    let c := (issue h (readyNode x q)).1
    malloc 16 h 16 = some (a, p) /\
    Write a (context a) p (emit (.i32 x)) b (context b) /\
    Write b (context b) link (emit (.ptr q)) c (context c) /\
    inputLayout.load c p .i32 4 = some (.i32 x) /\
    inputLayout.load c link .ptr 8 = some (.ptr q) := by
  have change (v w : Bytes) :
      (issue h v).1.set ((next h).id - 1) (some w) = (issue h w).1 := by
    simp [issue, next, List.set_eq_take_append_cons_drop]
  refine .intro rfl (.intro ((write_adequate .rfl .rfl).mpr (write_exact.mpr
    (.intro _ (.intro _ (.intro (newBlock h emptyNode) (.intro (valuePatch x)
      (change _ _).symm)))))) ?_)
  refine .intro ((write_adequate .rfl .rfl).mpr (write_exact.mpr
    (.intro _ (.intro _ (.intro (newBlock h (valueNode x)) (.intro (linkPatch x q)
      (change _ _).symm)))))) ?_
  constructor
  . rw [Layout.load, Gnosis.Libraries.Memory.read, newBlock]
    exact inputRoundTrip (.i32 x)
  . rw [Layout.load, Gnosis.Libraries.Memory.read]
    simp only [newBlock]
    exact inputRoundTrip (.ptr q)

/-- Every live node is backed by a byte allocation, and all live
allocations are accounted for. Heap enumeration order is irrelevant. -/
structure Backs (s : ApiState) (h : Heap) : Prop where
  frontier : s.nextId = (next h).id
  live : forall id v, Membership.mem s.heap (id, v) ->
    exists data, lookup h id = some data /\ Image v data
  complete : forall id data, lookup h id = some data ->
    exists v, Membership.mem s.heap (id, v) /\ Image v data

theorem initial : Backs ApiState.initial [] := by
  refine .mk rfl ?_ ?_
  . intro id v hit
    cases hit
  . intro id data hit
    cases id <;> cases hit

/- Build a chain of nodes over an arbitrary initial heap and tail. -/
namespace Chain

def fresh (s : ApiState) : Ptr := { id := s.nextId }

def raw (s : ApiState) : ApiState :=
  { s with
    nextId := s.nextId + 1
    used := s.nextId :: s.used
    heap := (s.nextId, .raw) :: s.heap }

def populated (s : ApiState) (x : Int32) : ApiState :=
  { raw s with heap := (s.nextId, .value x) :: s.heap }

def ready (s : ApiState) (p : Ptr) (x : Int32) : ApiState :=
  { raw s with heap := (s.nextId, .ready x p) :: s.heap }

theorem allocated (s : ApiState) (safe : s.allocatorSound) :
    ApiStep s (.alloc (some (fresh s))) (raw s) := by
  have valid := s.next_identity_fresh safe
  exact .allocSuccess s (fresh s) rfl (Bool.eq_false_iff.mpr
    (fun hit => valid.2 (List.contains_iff_mem.mp hit))) (beq_eq_false_iff_ne.mpr valid.1)

theorem stored (s : ApiState) (x : Int32) :
    ApiStep (raw s) (.storeValue (fresh s) x) (populated s x) := by
  apply ApiStep.storeValue
  simp [apiUpdateNode, raw, fresh]

theorem linked (s : ApiState) (p : Ptr) (x : Int32) :
    ApiStep (populated s x) (.storeNext (fresh s) p) (ready s p x) := by
  apply ApiStep.storeNext
  simp [apiUpdateNode, populated, fresh]

def result : ApiState -> Ptr -> List Int32 -> Prod ApiState Ptr
  | s, p, [] => (s, p)
  | s, p, x :: xs => result (ready s p x) (fresh s) xs

theorem resultWalk (xs : List Int32) (s : ApiState) (p : Ptr) (vs : List Int32)
    (safe : s.allocatorSound) (old : Linear.Walk (Linear.cells s.heap) p vs) :
    Linear.Walk (Linear.cells (result s p xs).1.heap) (result s p xs).2 (xs.reverse ++ vs) := by
  induction xs generalizing s p vs with
  | nil => exact old
  | cons x xs ih =>
    have safe' : (ready s p x).allocatorSound :=
      (allocated s safe).preservesAllocatorSound safe
    have ext : Linear.Walk (Linear.cells (ready s p x).heap) (fresh s) (x :: vs) :=
      .next (fresh s) x (s.next_identity_fresh safe).1 .rfl old
    simpa only [result, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      using ih (ready s p x) (fresh s) (x :: vs) safe' ext

end Chain

theorem extend {s : ApiState} {h : Heap} (back : Backs s h) (x : Int32) (q : UInt64) :
    Backs (Chain.ready s {id := q.toNat} x) (issue h (readyNode x q)).1 := by
  refine .mk ?_ ?_ ?_
  . simp [Chain.ready, Chain.raw, issue, next, back.frontier]
  . intro id v hit
    cases hit with
    | head =>
      rw [back.frontier]
      exact .intro _ (.intro (newBlock h _) (.ready x q))
    | tail _ prev =>
      let .intro data (.intro found image) := back.live id v prev
      exact .intro data (.intro ((prior _ (issued found).2).trans found) image)
  . intro id data hit
    have bound := (issued hit).2
    simp only [issue, List.length_append, List.length_cons, List.length_nil] at bound
    by_cases earlier : id <= h.length
    . rw [prior _ earlier] at hit
      let .intro v (.intro prev image) := back.complete id data hit
      exact .intro v (.intro (.tail _ prev) image)
    . have same : id = (next h).id := by unfold next; simp; omega
      rw [same, newBlock] at hit
      cases hit
      rw [same, <- back.frontier]
      exact .intro _ (.intro (.head _) (.ready x q))

/-- Translate a successful construction into raw allocations. A missing
representable pointer rejects the translation instead of truncating it. -/
def materialize : Heap -> Ptr -> List Int32 -> Option Heap
  | h, _, [] => some h
  | h, p, x :: xs =>
    if valid : p.id < UInt64.size then
      let q := UInt64.ofNatLT p.id valid
      materialize (issue h (readyNode x q)).1 { id := (next h).id } xs
    else none

theorem materialize_exact {s : ApiState} {h : Heap} {p : Ptr} (back : Backs s h)
    (xs : List Int32) (ptr : p.id < UInt64.size)
    (fits : s.nextId + xs.length <= UInt64.size) :
    exists t, materialize h p xs = some t /\ Backs (Chain.result s p xs).1 t := by
  induction xs generalizing h p s with
  | nil => exact .intro _ (.intro rfl back)
  | cons x xs ih =>
    let q := UInt64.ofNatLT p.id ptr
    simp only [materialize, dite_eq_left ptr]
    rw [List.length_cons] at fits
    rw [Chain.result]
    have bound : s.nextId < UInt64.size := by omega
    have room : (Chain.ready s p x).nextId + xs.length <= UInt64.size := by
      change s.nextId + 1 + xs.length <= UInt64.size
      omega
    have ext : Backs (Chain.ready s p x) (issue h (readyNode x q)).1 := extend back x q
    rw [<- back.frontier]
    exact ih ext (p := Chain.fresh s) bound room

theorem chainBytes (xs : List Int32) (fits : 1 + xs.length <= UInt64.size) :
    exists t, materialize [] Ptr.null xs = some t /\
      Backs (Chain.result .initial Ptr.null xs).1 t /\ Linear.Unique (context t) := by
  let .intro t (.intro ok back) :=
    materialize_exact initial xs (p := Ptr.null) (by decide) fits
  exact .intro t (.intro ok (.intro back (unique_context t)))

end Gnosis.Language.Memory
