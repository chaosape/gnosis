import Language.ApiDerivability
import Language.ApiAdequacy
import Language.ApiResources
import Language.ApiReplay

namespace Gnosis.Language.Tests.Derivability

open Gnosis.Language
open Gnosis.Language.ApiAdequacy
open Gnosis.Language.ApiDerivability

example (state : ApiState) :
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutFree
      (Logic.HigherOrder.Nominal.PredicateWorld.History.empty
        (S := ApiLogic.signature) (N := [])) []
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.call
        ApiLogic.equations ApiLogic.allocStepSlot
        (Libraries.Object.unarySubstitution
          (Libraries.Object.quote (ApiCode.step state (.alloc none) state)))) :=
  allocFailureDerivation state

example {state next : ApiState} {pointer : Ptr}
    (transition : ApiStep state (.alloc (some pointer)) next) :
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutFree
      (Logic.HigherOrder.Nominal.PredicateWorld.History.empty
        (S := ApiLogic.signature) (N := [])) []
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.call
        ApiLogic.equations ApiLogic.allocStepSlot
        (Libraries.Object.unarySubstitution
          (Libraries.Object.quote
            (ApiCode.step state (.alloc (some pointer)) next)))) :=
  allocSuccessTransitionDerivation transition

example (state : ApiState) (handle : Int32) (result : DrawResult)
    (opened : state.openRng = some handle) :
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutFree
      (Logic.HigherOrder.Nominal.PredicateWorld.History.empty
        (S := ApiLogic.signature) (N := [])) []
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.call
        ApiLogic.equations ApiLogic.drawStepSlot
        (Libraries.Object.unarySubstitution
          (Libraries.Object.quote
            (ApiCode.step state (.draw handle result) state)))) :=
  drawStepDerivation state handle result opened

example (state : ApiState) (sound : state.allocatorSound) :
    ApiStep state (.alloc none) state :=
  allocationStep_of_derivation sound (allocFailureDerivation state)

example {state next : ApiState} {event : Event}
    (sound : state.allocatorSound)
    (derivation : Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutFree
      (Logic.HigherOrder.Nominal.PredicateWorld.History.empty
        (S := ApiLogic.signature) (N := [])) []
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.call
        ApiLogic.equations ApiLogic.allocStepSlot
        (Libraries.Object.unarySubstitution
          (Libraries.Object.quote (ApiCode.step state event next))))) :
    ApiStep state event next :=
  Gnosis.Language.ApiAdequacy.allocationStep_of_derivation sound derivation

open ApiCorrespondence ApiResources

-- These tests check the internal trace relation, including the final state.
example : TraceQuery .initial [.rngOpen 4 (some 4), .draw 4 .error, .rngClose 4 0]
    .initial :=
  (trace_iff _ _ _ initial).mpr
    (.cons (.openSuccess _ _ (by decide) rfl)
      (.cons (.draw _ _ _ rfl) (.cons (.close _ _ _ rfl) (.nil _))))

example (t : ApiState) : Not (TraceQuery .initial [.draw 4 (.ok 7)] t) := by
  intro h
  cases (trace_iff _ _ _ initial).mp h with
  | cons first _ =>
    cases first with
    | draw _ _ openEq => cases openEq

example : TraceQuery .initial [.stdoutWrite [49, 52, 10] 1, .stdoutWrite [52, 10] (-1)]
    { stdout := [49] } :=
  (trace_iff _ _ _ initial).mpr
    (.cons (.stdoutWrite _ _ _ 1 rfl (by decide))
      (.cons (.stdoutWrite _ _ _ 0 rfl (by decide)) (.nil _)))

example (t : ApiState) : Not (TraceQuery .initial [.stdoutWrite [65] 2] t) := by
  intro h
  cases (trace_iff _ _ _ initial).mp h with
  | cons first _ =>
    cases first with
    | stdoutWrite _ _ _ _ ok =>
      have bad : acceptedPrefix [65] 2 = none := by decide
      rw [bad] at ok
      cases ok

private def issue : ApiState := { heap := [(1, .raw)], used := [1], nextId := 2 }

example : TraceQuery .initial [.alloc (some { id := 1 })] issue :=
  (trace_iff _ _ _ initial).mpr
    (.cons (.allocSuccess _ _ rfl rfl rfl) (.nil _))

-- The fresh cell would collide with the caller's frame.
example (f : Store) (busy : f (.cell 1) = some .leaf) :
    Not (Permitted f .initial (.alloc (some { id := 1 })) issue) := by
  intro h
  have after := ((permitted_iff _ _ _ f initial).mp h).2.2
  exact Libraries.Api.Store.exclusive (x := owned issue) (v := .leaf) rfl busy after

-- A passive external claim survives the allocation.
private def external : Store
  | .external 7 => some .leaf
  | _ => none

example : Permitted external .initial (.alloc (some { id := 1 })) issue := by
  have fits : Fits .initial external :=
    .intro rfl (.intro rfl (.intro rfl (fun _ _ => rfl)))
  have step : ApiStep .initial (.alloc (some { id := 1 })) issue :=
    .allocSuccess _ _ rfl rfl rfl
  exact (permitted_iff _ _ _ _ initial).mpr
    (.intro step (.intro (ApiResources.join fits) (ApiResources.join (preserved step fits))))

-- A malformed heap can match a later value in SL. It violates Good.
private def badHeap : ApiState := { heap := [(1,.raw), (1,.value 7)], nextId := 2 }

example : Not (Good badHeap) := by
  intro h
  have bad := h.2.1
  simp [Keys, badHeap] at bad

example : Libraries.Api.Holds Libraries.Services.program Libraries.Services.lookupSlot
    (Libraries.Services.triple (ApiCode.heap badHeap.heap)
      (Libraries.Object.natCode 1) (ApiCode.node (.value 7))) :=
  (ApiCorrespondence.lookup ..).mpr (.intro (.value 7) (.intro (.tail _ (.head _)) rfl))

-- Replay includes explicit environment replies. A second free cannot
-- be hidden by claiming the same empty heap at the end.
private def doubleFree : List Event :=
  [.alloc (some { id := 1 }), .release { id := 1 }, .release { id := 1 }]

example (t : ApiState) : Not (TraceQuery .initial doubleFree t) := by
  rw [<- replay_iff _ _ _ initial]
  have bad : replayTrace .initial doubleFree = none := by decide
  rw [bad]
  exact nofun

-- Evidence fixes the exact final state, even if two runs report the
-- same stdout, heap and RNG but different allocator histories.
example (t : ApiState)
    (h : TraceQuery .initial [.alloc (some { id := 1 }), .release { id := 1 }] t) :
    t = { used := [1], nextId := 2 } := by
  apply traceUnique initial h
  rw [<- replay_iff _ _ _ initial]
  decide

end Gnosis.Language.Tests.Derivability
