import Language.ApiSteps
import Language.Interpreter

/-! API trace adequacy, including every intermediate state. The
interpreter corollary applies to failures as well as successful runs.
It does not specify how a program chooses its next instruction. -/

namespace Gnosis.Language.ApiCorrespondence

open Gnosis.Libraries
open Gnosis.Libraries.Object
open ApiCode

def TraceQuery (s : ApiState) (es : List Event) (t : ApiState) :=
  Api.Provable Services.program Services.traceSlot
    (Services.triple (state s) (list event es) (state t))

theorem trace_iff (s : ApiState) (es : List Event) (t : ApiState) (inv : Good s) :
    TraceQuery s es t <-> ApiTrace s es t := by
  unfold TraceQuery
  rw [Api.adequate]
  induction es generalizing s with
  | nil =>
    rw [list, Services.trace_nil]
    constructor
    . intro eq
      rw [state_injective eq]
      exact .nil _
    . intro trace
      cases trace
      rfl
  | cons e es ih =>
    rw [list, Services.trace_cons]
    constructor
    . intro h
      let .intro mid (.intro first tail) := h
      let .intro x (.intro step eq) := (recoverStep s mid e inv).mp first
      subst mid
      exact .cons step ((ih x (preserves step inv)).mp tail)
    . intro trace
      cases trace with
      | cons step tail =>
        exact .intro (state _) (.intro
          ((recoverStep _ _ _ inv).mpr (.intro _ (.intro step rfl)))
          ((ih _ (preserves step inv)).mpr tail))

theorem runWithFuel_SL (program : Program) (args : List Value) (script : Script) (fuel : Nat) :
    TraceQuery ApiState.initial (runWithFuel program args script fuel).trace
      (runWithFuelHistory program args script fuel).history.final :=
  (trace_iff _ _ _ initial).mpr (runWithFuel_apiTrace program args script fuel)

end Gnosis.Language.ApiCorrespondence
