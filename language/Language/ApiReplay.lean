import Language.ApiTrace

/-! Exact executable checking for a fixed typed event list. All
environmental replies are part of the input. No program is searched. -/

namespace Gnosis.Language

open ApiCorrespondence
open Gnosis.Libraries

theorem ApiStep.checked {s e t} (h : ApiStep s e t) :
    checkedStep s e = some (Subtype.mk t h) := by
  cases h <;> simp_all [checkedStep]
  case allocSuccess p eq fresh _ => simpa [eq] using fresh
  all_goals split <;> simp_all <;> grind

theorem ApiTrace.checked {s es t} (h : ApiTrace s es t) :
    replayChecked s es = some (Subtype.mk t h) := by
  induction h with
  | nil => rfl
  | cons step _ ih => simp [replayChecked, step.checked, ih]

theorem ApiTrace.replay {s es t} (h : ApiTrace s es t) :
    replayTrace s es = some t := by
  induction h with
  | nil => rfl
  | cons step _ ih => simp [replayTrace, applyEvent?, step.checked, ih]

theorem replayAgreement (s : ApiState) (es : List Event) :
    replayTrace s es = (replayChecked s es).map Subtype.val := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [replayTrace, applyEvent?, replayChecked]
    cases checkedStep s e with
    | none => rfl
    | some step =>
      simp only [Option.map_some, ih]
      cases replayChecked step.val es <;> rfl

theorem replay_iff (s : ApiState) (es : List Event) (t : ApiState) (inv : Good s) :
    replayTrace s es = some t <-> TraceQuery s es t := by
  rw [trace_iff _ _ _ inv]
  constructor
  . rw [replayAgreement]
    intro h
    let .intro x (.intro _ eq) := Option.map_eq_some_iff.mp h
    rw [<- eq]
    exact x.property
  . exact ApiTrace.replay

theorem traceUnique {s es x y} (inv : Good s)
    (a : TraceQuery s es x) (b : TraceQuery s es y) : x = y :=
  Option.some.inj (((replay_iff _ _ _ inv).mpr a).symm.trans ((replay_iff _ _ _ inv).mpr b))

/-- Acceptance covers the event sequence and the three observable API
fields in matchesRun. It says nothing about program control or exit. -/
theorem runHasValidApiTrace_iff (run : RunResult) :
    runHasValidApiTrace run = true <->
      exists t, TraceQuery .initial run.trace t /\ t.matchesRun run = true := by
  constructor
  . intro ok
    unfold runHasValidApiTrace at ok
    cases h : checkApiTrace run with
    | none => simp [h] at ok
    | some valid =>
      exact .intro valid.final (.intro ((trace_iff _ _ _ initial).mpr valid.trace) valid.agrees)
  . intro h
    let .intro t (.intro proof agrees) := h
    have replay := ((trace_iff _ _ _ initial).mp proof).checked
    simp [runHasValidApiTrace, checkApiTrace, replay, agrees]

theorem runWithFuel_replays (program : Program) (args : List Value)
    (script : Script) (fuel : Nat) :
    runHasValidApiTrace (runWithFuel program args script fuel) = true :=
  (runHasValidApiTrace_iff _).mpr (.intro _ (.intro (runWithFuel_SL program args script fuel)
    (runWithFuel_stateAgrees program args script fuel)))

end Gnosis.Language
