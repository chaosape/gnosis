import Language.ApiHeap

/-! Adequacy for typed events. The last argument of rawStep is
unrestricted. Each proof recovers a typed successor from a ground
query, ruling out malformed intermediate states in the trace rule. -/

namespace Gnosis.Language.ApiCorrespondence

open Gnosis.Libraries
open Gnosis.Libraries.Object
open ApiCode

def select : Event -> Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Slot
    Services.relations [U]
  | .rngOpen _ _ => Services.openStepSlot
  | .alloc _ => Services.allocStepSlot
  | .draw _ _ => Services.drawStepSlot
  | .storeValue _ _ => Services.storeValueStepSlot
  | .storeNext _ _ => Services.storeNextStepSlot
  | .loadValue _ _ => Services.loadValueStepSlot
  | .loadNext _ _ => Services.loadNextStepSlot
  | .release _ => Services.releaseStepSlot
  | .rngClose _ _ => Services.closeStepSlot
  | .stdoutWrite _ _ => Services.writeStepSlot

def rawStep (s : ApiState) (e : Event) (b : Data) : Prop :=
  Api.Holds Services.program (select e) (Services.triple (state s) (event e) b)

theorem select_iff (s : ApiState) (e : Event) (b : Data) :
    Api.Holds Services.program Services.stepSlot (Services.triple (state s) (event e) b) <->
      rawStep s e b := by
  cases e <;> simp [rawStep, select, event, Services.dispatch, tagCode]

variable (s : ApiState) (b : Data)

private theorem close (handle ret : Int32) :
    rawStep s (.rngClose handle ret) b <-> Answer s (.rngClose handle ret) b := by
  have law := Services.closeShape (heap s.heap) (list natCode s.used) (natCode s.nextId)
    (option int32 s.openRng) (list byte s.stdout) b (int32 handle) (int32 ret)
  refine law.trans ?_
  constructor
  . intro h
    have eq : s.openRng = some handle := option_injective int32_injective h.1
    exact .intro _ (.intro (.close s handle ret eq) h.2)
  . intro h
    let .intro x (.intro step eq) := h
    cases step with
    | close _ _ yes => rw [yes]; exact .intro rfl eq

private theorem opening (ret : Int32) (handle : Option Int32) :
    rawStep s (.rngOpen ret handle) b <-> Answer s (.rngOpen ret handle) b := by
  have law := Services.openShape (heap s.heap) (list natCode s.used) (natCode s.nextId)
    (option int32 s.openRng) (list byte s.stdout) b (int32 ret) (option int32 handle)
  refine law.trans ?_
  have sign : ret >= 0 <-> 0 <= ret.toInt := by
    change (0 : Int32) <= ret <-> _
    rw [Int32.le_iff_toInt_le, Int32.toInt_zero]
  constructor
  . intro h
    cases h with
    | inl ok =>
      let .intro x (.intro shut (.intro val (.intro equal last))) := ok
      have closed : s.openRng = none := option_injective int32_injective shut
      have pos : ret >= 0 := by
        rw [sign]
        by_cases neg : ret.toInt < 0
        . simp [int32, neg] at val
        . omega
      rw [<- val] at equal last
      have handles : handle = some ret := option_injective int32_injective equal
      subst handle
      exact .intro _ (.intro (.openSuccess s ret pos closed) last)
    | inr fail =>
      let .intro x (.intro shut (.intro val (.intro equal last))) := fail
      have closed : s.openRng = none := option_injective int32_injective shut
      have neg : Not (ret >= 0) := by
        rw [sign]
        intro pos
        simp [int32, Int.not_lt.mpr pos] at val
      have no : handle = none := option_injective int32_injective equal
      subst handle
      rw [<- shut] at last
      exact .intro _ (.intro (.openFailure s ret neg closed) last)
  . intro h
    let .intro x (.intro step eq) := h
    cases step with
    | openSuccess _ pos closed =>
      have nonneg := Int.not_lt.mpr (sign.mp pos)
      rw [closed]
      exact .inl (.intro (natCode ret.toInt.natAbs) (by simpa [int32, nonneg, option, state, pair, Services.state] using eq))
    | openFailure _ neg closed =>
      have lt : ret.toInt < 0 := by rw [sign] at neg; omega
      rw [closed]
      refine .inr (.intro (natCode ret.toInt.natAbs) (.intro rfl (.intro ?_ (.intro rfl ?_))))
      . simp [int32, lt]
      . simp [state, pair, closed, option] at eq
        exact eq

private theorem storeValue (p : Ptr) (v : Int32) (inv : Good s) :
    rawStep s (.storeValue p v) b <-> Answer s (.storeValue p v) b := by
  have law := Services.storeValueShape (heap s.heap) (list natCode s.used) (natCode s.nextId)
    (option int32 s.openRng) (list byte s.stdout) b (ptr p) (int32 v)
  refine law.trans ?_
  have exactHeap := Change.exactResult (.putValue v) p.id s.heap
  constructor
  . intro h
    let .intro next (.intro eq update) := h
    let .intro ys (.intro done same) := (exactHeap next inv.2.1).mp update
    subst next
    exact .intro _ (.intro (.storeValue s p v ys done) eq)
  . intro h
    let .intro x (.intro step eq) := h
    cases step with
    | storeValue _ _ ys done =>
      exact .intro (heap ys) (.intro eq
        ((exactHeap _ inv.2.1).mpr (.intro ys (.intro done rfl))))

private theorem storeNext (p : Ptr) (v : Ptr) (inv : Good s) :
    rawStep s (.storeNext p v) b <-> Answer s (.storeNext p v) b := by
  have law := Services.storeNextShape (heap s.heap) (list natCode s.used) (natCode s.nextId)
    (option int32 s.openRng) (list byte s.stdout) b (ptr p) (ptr v)
  refine law.trans ?_
  have exactHeap := Change.exactResult (.putNext v) p.id s.heap
  constructor
  . intro h
    let .intro next (.intro eq update) := h
    let .intro ys (.intro done same) := (exactHeap next inv.2.1).mp update
    subst next
    exact .intro _ (.intro (.storeNext s p v ys done) eq)
  . intro h
    let .intro x (.intro step eq) := h
    cases step with
    | storeNext _ _ ys done =>
      exact .intro (heap ys) (.intro eq
        ((exactHeap _ inv.2.1).mpr (.intro ys (.intro done rfl))))

private theorem release (p : Ptr) (inv : Good s) :
    rawStep s (.release p) b <-> Answer s (.release p) b := by
  have law := Services.releaseShape (heap s.heap) (list natCode s.used) (natCode s.nextId)
    (option int32 s.openRng) (list byte s.stdout) b (ptr p)
  refine law.trans ?_
  have exactHeap := Change.exactResult .remove p.id s.heap
  constructor
  . intro h
    let .intro next (.intro eq update) := h
    let .intro ys (.intro done same) := (exactHeap next inv.2.1).mp update
    subst next
    exact .intro _ (.intro (.release s p ys done) eq)
  . intro h
    let .intro x (.intro step eq) := h
    cases step with
    | release _ ys done =>
      exact .intro (heap ys) (.intro eq
        ((exactHeap _ inv.2.1).mpr (.intro ys (.intro done rfl))))

private theorem loadValue (p : Ptr) (v : Int32) (inv : Good s) :
    rawStep s (.loadValue p v) b <-> Answer s (.loadValue p v) b := by
  have law := Services.loadValueShape (heap s.heap) (list natCode s.used) (natCode s.nextId)
    (option int32 s.openRng) (list byte s.stdout) b (ptr p) (int32 v)
  refine law.trans ?_
  have look := fun z => lookupExact s.heap p.id z inv.2.1
  constructor
  . intro h
    cases h with
    | inl simple =>
      let .intro key (.intro n (.intro found eq)) := (look _).mp simple.2
      have same : Node.value v = n := node_injective eq
      subst n
      exact .intro s (.intro (.loadValue s p v _ key found rfl) simple.1)
    | inr full =>
      let .intro z (.intro same h) := full
      let .intro key (.intro n (.intro found eq)) := (look _).mp h
      have ok : n.value? = some v := by
        cases n with
        | raw | value => cases eq
        | ready w q =>
          have value : v = w := int32_injective (Data.fork.inj (Data.fork.inj eq).2).1
          subst w
          rfl
      exact .intro s (.intro (.loadValue s p v n key found ok) same)
  . intro h
    let .intro x (.intro step eq) := h
    cases step with
    | loadValue _ _ n key found ok =>
      cases n with
      | raw => cases ok
      | value w =>
        cases ok
        exact .inl (.intro eq ((look _).mpr (.intro key (.intro _ (.intro found rfl)))))
      | ready w q =>
        cases ok
        exact .inr (.intro (ptr q) (.intro eq
          ((look _).mpr (.intro key (.intro _ (.intro found rfl))))))

private theorem loadNext (p v : Ptr) (inv : Good s) :
    rawStep s (.loadNext p v) b <-> Answer s (.loadNext p v) b := by
  have law := Services.loadNextShape (heap s.heap) (list natCode s.used) (natCode s.nextId)
    (option int32 s.openRng) (list byte s.stdout) b (ptr p) (ptr v)
  refine law.trans ?_
  have look := fun z => lookupExact s.heap p.id z inv.2.1
  constructor
  . intro h
    let .intro z (.intro same h) := h
    let .intro key (.intro n (.intro found eq)) := (look _).mp h
    have ok : n.next? = some v := by
      cases n with
      | raw | value => cases eq
      | ready w q =>
        have next : v = q := ptr_injective (Data.fork.inj (Data.fork.inj eq).2).2
        subst q
        rfl
    exact .intro s (.intro (.loadNext s p v n key found ok) same)
  . intro h
    let .intro x (.intro step eq) := h
    cases step with
    | loadNext _ _ n key found ok =>
      cases n with
      | raw | value => cases ok
      | ready w q =>
        cases ok
        exact .intro (int32 w) (.intro eq
          ((look _).mpr (.intro key (.intro _ (.intro found rfl)))))

theorem recoverStep (e : Event) (inv : Good s) :
    Api.Holds Services.program Services.stepSlot (Services.triple (state s) (event e) b) <->
      exists x, ApiStep s e x /\ b = state x := by
  rw [select_iff]
  cases e with
  | rngOpen ret handle => exact opening s b ret handle
  | alloc p => exact allocationRaw s b p inv.1
  | draw handle result => exact drawRaw s b handle result
  | storeValue p v => exact storeValue s b p v inv
  | storeNext p v => exact storeNext s b p v inv
  | loadValue p v => exact loadValue s b p v inv
  | loadNext p v => exact loadNext s b p v inv
  | release p => exact release s b p inv
  | rngClose handle ret => exact close s b handle ret
  | stdoutWrite bytes ret => exact writeRaw s b bytes ret

theorem step_iff (e : Event) (t : ApiState) (inv : Good s) :
    Query Services.stepSlot s e t <-> ApiStep s e t := by
  exact (Api.adequate ..).trans ((recoverStep s (state t) e inv).trans (answer_iff ..))

end Gnosis.Language.ApiCorrespondence
