import Language.ApiLogic
import Libraries.Api.Steps
import Libraries.Api.Adequacy

/-! The bridge between typed events and the reusable relational program.
These statements concern the checked slots, rather than an arbitrary
untyped transition over malformed trees. -/

namespace Gnosis.Language.ApiCorrespondence

open Gnosis.Libraries
open Gnosis.Libraries.Object
open ApiCode

abbrev Query (i : Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Slot
    Services.relations [U]) (before : ApiState) (ev : Event) (after : ApiState) :=
  Api.Provable Services.program i (ApiCode.step before ev after)

/-- The general theorem applies to every relation in the original SL family. -/
theorem family_iff (i : Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Slot
    Services.relations [U]) (d : Data) :
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutFree
      (Logic.HigherOrder.Nominal.PredicateWorld.History.empty (S := signature) (N := [])) []
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.call
        ApiLogic.equations i (unarySubstitution (Object.quote d))) <->
      Api.Holds Services.program i d :=
  Api.adequate Services.program i d

def Answer (s : ApiState) (e : Event) (b : Data) :=
  exists t, ApiStep s e t /\ b = state t

variable (s : ApiState) (b : Data)

theorem allocationRaw (p : Option Ptr) (inv : s.allocatorSound) :
    Api.Holds Services.program Services.allocStepSlot
      (Services.triple (state s) (event (.alloc p)) b) <-> Answer s (.alloc p) b := by
  have law := Services.allocShape (heap s.heap) (list natCode s.used) (natCode s.nextId)
    (option int32 s.openRng) (list byte s.stdout) b (option ptr p)
  refine law.trans ?_
  constructor
  . intro h
    cases h with
    | inl failed =>
      have no : p = none := option_injective ptr_injective failed.1
      subst p
      exact .intro s (.intro (.allocFailure s) failed.2)
    | inr ok =>
      let ptr : Ptr := { id := s.nextId }
      have eq : p = some ptr := option_injective ptr_injective ok.1
      subst p
      have good := s.next_identity_fresh inv
      have fresh : s.used.contains ptr.id = false := by
        simp [ptr]
        exact good.2
      have nonnull : ptr.isNull = false := by simp [Ptr.isNull, ptr, good.1]
      exact .intro _ (.intro (.allocSuccess s ptr rfl fresh nonnull) ok.2)
  . intro h
    let .intro t (.intro step eq) := h
    cases step with
    | allocFailure => exact .inl (.intro rfl eq)
    | allocSuccess p same _ _ =>
      rw [<- same] at eq
      rw [<- same]
      exact .inr (.intro rfl eq)

theorem drawRaw (handle : Int32) (result : DrawResult) :
    Api.Holds Services.program Services.drawStepSlot
      (Services.triple (state s) (event (.draw handle result)) b) <->
        Answer s (.draw handle result) b := by
  have law := Services.drawShape (heap s.heap) (list natCode s.used) (natCode s.nextId)
    (option int32 s.openRng) (list byte s.stdout) b (int32 handle) (drawResult result)
  refine law.trans ?_
  constructor
  . intro h
    have opened : s.openRng = some handle := option_injective int32_injective h.1
    have eq := h.2
    rw [<- h.1] at eq
    exact .intro s (.intro (.draw s handle result opened) eq)
  . intro h
    let .intro t (.intro step eq) := h
    cases step with
    | draw _ _ opened =>
      rw [opened]
      refine .intro rfl ?_
      simpa [state, pair, opened, option, Services.state] using eq

private theorem encodedBytes (xs : List UInt8) :
    list byte xs = Services.vector byte xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [list, Services.vector, ih]

theorem writeAppend (bytes out : List UInt8) (n : Nat) (next : Data) :
    (exists pre, Api.Holds Services.program Services.takeSlot
        (Services.triple (list byte bytes) (natCode n) pre) /\
      Api.Holds Services.program Services.appendSlot
        (Services.triple (list byte out) pre next)) <->
      n <= bytes.length /\ next = list byte (out ++ bytes.take n) := by
  simp only [encodedBytes, Services.take_iff, and_assoc, exists_and_left,
    exists_eq_left, Services.append_iff]

private theorem nonempty (bytes : List UInt8) :
    (exists x xs, list byte bytes = Data.fork x xs) <-> (!bytes.isEmpty) = true := by
  cases bytes <;> simp [list]

private theorem writeShape (bytes : List UInt8) (ret : Int64) :
    Api.Holds Services.program Services.writeStepSlot
      (Services.triple (state s) (event (.stdoutWrite bytes ret)) b) <->
      (!bytes.isEmpty) = true /\
      exists k, acceptedPrefix bytes ret = some k /\
        b = state { s with stdout := s.stdout ++ bytes.take k } := by
  have law := Services.writeShape (heap s.heap) (list natCode s.used) (natCode s.nextId)
    (option int32 s.openRng) (list byte s.stdout) b (list byte bytes) (int64 ret)
  refine law.trans ?_
  have sign : ret < 0 <-> ret.toInt < 0 := by rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  by_cases neg : ret.toInt < 0
  . simp [int64, neg, nonempty, acceptedPrefix, sign, state, Services.state, pair,
      and_left_comm, and_comm, and_assoc]
  . have mag : ret.toInt.natAbs = ret.toInt.toNat := by omega
    simp [int64, neg, nonempty, acceptedPrefix, sign, mag, and_assoc]
    constructor
    . intro h
      let .intro pre (.intro next (.intro eq (.intro ok steps))) := h
      have result := (writeAppend bytes s.stdout ret.toInt.toNat next).mp (.intro pre steps)
      rw [result.2] at eq
      exact .intro ok (.intro result.1 eq)
    . intro h
      let .intro pre steps := (writeAppend bytes s.stdout ret.toInt.toNat _).mpr
        (.intro h.2.1 rfl)
      exact .intro pre (.intro _ (.intro h.2.2 (.intro h.1 steps)))

theorem writeRaw (bytes : List UInt8) (ret : Int64) :
    Api.Holds Services.program Services.writeStepSlot
      (Services.triple (state s) (event (.stdoutWrite bytes ret)) b) <->
        Answer s (.stdoutWrite bytes ret) b := by
  rw [writeShape]
  constructor
  . intro h
    let .intro n ok := h.2
    exact .intro _ (.intro (.stdoutWrite s bytes ret n h.1 ok.1) ok.2)
  . intro h
    let .intro t (.intro step eq) := h
    cases step with
    | stdoutWrite _ _ n ne count => exact .intro ne (.intro n (.intro count eq))

theorem answer_iff (e : Event) (t : ApiState) :
    Answer s e (state t) <-> ApiStep s e t := by
  constructor
  . intro h
    let .intro x (.intro step same) := h
    rw [state_injective same]
    exact step
  . exact fun h => .intro t (.intro h rfl)

theorem allocation_iff (t : ApiState) (p : Option Ptr) (inv : s.allocatorSound) :
    Query Services.allocStepSlot s (.alloc p) t <-> ApiStep s (.alloc p) t :=
  (Api.adequate ..).trans ((allocationRaw s (state t) p inv).trans (answer_iff ..))

theorem draw_iff (t : ApiState) (handle : Int32) (result : DrawResult) :
    Query Services.drawStepSlot s (.draw handle result) t <->
      ApiStep s (.draw handle result) t :=
  (Api.adequate ..).trans ((drawRaw s (state t) handle result).trans (answer_iff ..))

theorem write_iff (t : ApiState) (bytes : List UInt8) (ret : Int64) :
    Query Services.writeStepSlot s (.stdoutWrite bytes ret) t <->
      ApiStep s (.stdoutWrite bytes ret) t :=
  (Api.adequate ..).trans ((writeRaw s (state t) bytes ret).trans (answer_iff ..))

end Gnosis.Language.ApiCorrespondence
