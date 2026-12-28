import Language.Model

/-! Independent transition rules for the first logical API fragment.

This module does not execute the source program.  It replays recorded external
events against an abstract heap, RNG session and stdout history.  Language.ApiTrace
proves agreement with the library SL theory on well-formed states.
Replay alone does not prove that a program produced the event list. -/

namespace Gnosis.Language

structure ApiState where
  heap : List (Prod Nat Node) := []
  used : List Nat := []
  nextId : Nat := 1
  openRng : Option Int32 := none
  stdout : List UInt8 := []
  deriving Repr, DecidableEq

def ApiState.initial : ApiState := {}

/-- The concrete allocator issues fresh identities monotonically. This
    invariant says that every identity ever issued is below the next
    unissued one, so the next identity cannot collide with an old one. -/
def ApiState.allocatorSound (state : ApiState) : Prop :=
  And (0 < state.nextId) (forall id, List.Mem id state.used -> id < state.nextId)

theorem ApiState.initial_allocatorSound : ApiState.initial.allocatorSound := by
  constructor
  case left => simp [ApiState.initial]
  case right =>
    intro id member
    cases member

def apiUpdateNode (id : Nat) (update : Node -> Option Node)
    : List (Prod Nat Node) -> Option (List (Prod Nat Node))
  | [] => none
  | (key, node) :: rest =>
      if key == id then
        match update node with
        | none => none
        | some next => some ((key, next) :: rest)
      else
        match apiUpdateNode id update rest with
        | none => none
        | some next => some ((key, node) :: next)

def apiRemoveNode (id : Nat) : List (Prod Nat Node) -> Option (List (Prod Nat Node))
  | [] => none
  | (key, node) :: rest =>
      if key == id then some rest
      else
        match apiRemoveNode id rest with
        | none => none
        | some next => some ((key, node) :: next)

def acceptedPrefix (bytes : List UInt8) (returned : Int64) : Option Nat :=
  if returned < 0 then
    some 0
  else if returned.toInt.toNat <= bytes.length then
    some returned.toInt.toNat
  else
    none

/-- Relational form of the API rules.  The constructors name the environmental
outcomes explicitly.  In particular, success and failure are separate rules,
and a successful write accepts only a prefix of the supplied byte sequence. -/
inductive ApiStep : ApiState -> Event -> ApiState -> Prop where
  | openSuccess (state : ApiState) (handle : Int32) (positive : handle >= 0)
      (closed : state.openRng = none) :
      ApiStep state (.rngOpen handle (some handle))
        { state with openRng := some handle }
  | openFailure (state : ApiState) (status : Int32) (negative : Not (status >= 0))
      (closed : state.openRng = none) :
      ApiStep state (.rngOpen status none) state
  | allocFailure (state : ApiState) :
      ApiStep state (.alloc none) state
  | allocSuccess (state : ApiState) (pointer : Ptr)
      (monotonic : pointer.id = state.nextId)
      (fresh : state.used.contains pointer.id = false)
      (nonnull : pointer.isNull = false) :
      ApiStep state (.alloc (some pointer))
        { state with
          heap := (pointer.id, .raw) :: state.heap
          used := pointer.id :: state.used
          nextId := state.nextId + 1 }
  | draw (state : ApiState) (handle : Int32) (result : DrawResult)
      (opened : state.openRng = some handle) :
      ApiStep state (.draw handle result) state
  | storeValue (state : ApiState) (cell : Ptr) (value : Int32) (heap)
      (updated : apiUpdateNode cell.id (fun node => match node with
        | .raw => some (.value value)
        | _ => none) state.heap = some heap) :
      ApiStep state (.storeValue cell value) { state with heap := heap }
  | storeNext (state : ApiState) (cell next : Ptr) (heap)
      (updated : apiUpdateNode cell.id (fun node => match node with
        | .value value => some (.ready value next)
        | _ => none) state.heap = some heap) :
      ApiStep state (.storeNext cell next) { state with heap := heap }
  | loadValue (state : ApiState) (cell : Ptr) (value : Int32) (node : Node)
      (key : Nat)
      (present : state.heap.find? (fun entry => entry.1 == cell.id) = some (key, node))
      (contains : node.value? = some value) :
      ApiStep state (.loadValue cell value) state
  | loadNext (state : ApiState) (cell next : Ptr) (node : Node)
      (key : Nat)
      (present : state.heap.find? (fun entry => entry.1 == cell.id) = some (key, node))
      (contains : node.next? = some next) :
      ApiStep state (.loadNext cell next) state
  | release (state : ApiState) (cell : Ptr) (heap)
      (removed : apiRemoveNode cell.id state.heap = some heap) :
      ApiStep state (.release cell) { state with heap := heap }
  | close (state : ApiState) (handle status : Int32)
      (opened : state.openRng = some handle) :
      ApiStep state (.rngClose handle status) { state with openRng := none }
  | stdoutWrite (state : ApiState) (bytes : List UInt8) (returned : Int64)
      (accepted : Nat) (nonempty : !bytes.isEmpty)
      (acceptedEq : acceptedPrefix bytes returned = some accepted) :
      ApiStep state (.stdoutWrite bytes returned)
        { state with stdout := state.stdout ++ bytes.take accepted }

theorem ApiStep.preservesAllocatorSound {state event next}
    (step : ApiStep state event next) (sound : state.allocatorSound) :
    next.allocatorSound := by
  cases step with
  | allocSuccess pointer monotonic fresh nonnull =>
      have positive := sound.left
      have below := sound.right
      constructor
      case left => simp
      case right =>
        intro id member
        cases member with
        | head _ =>
            rw [monotonic]
            simp
        | tail _ older =>
            have less := below id older
            simp
            omega
  | _ =>
      simpa [ApiState.allocatorSound] using sound

/-- In every allocator-sound state, the next monotone identity is nonzero
    and absent from all previously issued identities. -/
theorem ApiState.next_identity_fresh (state : ApiState)
    (sound : state.allocatorSound) :
    And (Not (state.nextId = 0))
      (Not (List.Mem state.nextId state.used)) := by
  constructor
  case left => exact Nat.ne_of_gt sound.1
  case right =>
    intro member
    have less := sound.2 state.nextId member
    omega

inductive ApiTrace : ApiState -> List Event -> ApiState -> Prop where
  | nil (state : ApiState) : ApiTrace state [] state
  | cons {state next final} {event} {rest}
      (step : ApiStep state event next) (tail : ApiTrace next rest final) :
      ApiTrace state (event :: rest) final

theorem ApiTrace.snoc {state events middle} (trace : ApiTrace state events middle) :
    forall {event final}, ApiStep middle event final ->
      ApiTrace state (events ++ [event]) final := by
  induction trace with
  | nil state =>
      intro event final step
      exact .cons step (.nil final)
  | cons first rest ih =>
      intro event final step
      exact .cons first (ih step)

theorem ApiTrace.preservesAllocatorSound {state events final}
    (trace : ApiTrace state events final) (sound : state.allocatorSound) :
    final.allocatorSound := by
  induction trace with
  | nil _ => exact sound
  | cons step rest ih => exact ih (step.preservesAllocatorSound sound)

/-- A forward event list together with its checked transition proof. -/
structure ApiHistory where
  final : ApiState
  events : List Event
  trace : ApiTrace ApiState.initial events final

def ApiHistory.empty : ApiHistory :=
  { final := ApiState.initial
    events := []
    trace := .nil ApiState.initial }

def ApiHistory.record (history : ApiHistory) (event : Event) (next : ApiState)
    (step : ApiStep history.final event next) : ApiHistory :=
  { final := next
    events := history.events ++ [event]
    trace := history.trace.snoc step }

/-- Executable single-step checking together with the rule proof that justifies
the chosen target.  The proof is erased when this function is compiled. -/
def checkedStep (state : ApiState) (event : Event) :
    Option { target : ApiState // ApiStep state event target } :=
  match event with
  | .rngOpen status handle =>
      if closed : state.openRng = none then
        if positive : status >= 0 then
          if same : handle = some status then
            some (Subtype.mk { state with openRng := some status } (by
              simpa [same] using ApiStep.openSuccess state status positive closed))
          else
            none
        else
          if absent : handle = none then
            some (Subtype.mk state (by
              simpa [absent] using ApiStep.openFailure state status
                positive closed))
          else
            none
      else
        none
  | .alloc cell =>
      match cell with
      | none => some (Subtype.mk state (.allocFailure state))
      | some pointer =>
          if nonnull : pointer.isNull = false then
            if monotonic : pointer.id = state.nextId then
              if fresh : state.used.contains pointer.id = false then
                some (Subtype.mk { state with
                  heap := (pointer.id, .raw) :: state.heap
                  used := pointer.id :: state.used
                  nextId := state.nextId + 1 } (by
                    exact .allocSuccess state pointer monotonic fresh nonnull))
              else
                none
            else
              none
          else
            none
  | .draw handle result =>
      if opened : state.openRng = some handle then
        some (Subtype.mk state (.draw state handle result opened))
      else
        none
  | .storeValue cell value =>
      match updated : apiUpdateNode cell.id (fun node => match node with
        | .raw => some (.value value)
        | _ => none) state.heap with
      | none => none
      | some heap =>
          some (Subtype.mk { state with heap := heap }
            (.storeValue state cell value heap updated))
  | .storeNext cell next =>
      match updated : apiUpdateNode cell.id (fun node => match node with
        | .value value => some (.ready value next)
        | _ => none) state.heap with
      | none => none
      | some heap =>
          some (Subtype.mk { state with heap := heap }
            (.storeNext state cell next heap updated))
  | .loadValue cell value =>
      match found : state.heap.find? (fun entry => entry.1 == cell.id) with
      | none => none
      | some (key, node) =>
          if contains : node.value? = some value then
            some (Subtype.mk state (.loadValue state cell value node key found contains))
          else
            none
  | .loadNext cell next =>
      match found : state.heap.find? (fun entry => entry.1 == cell.id) with
      | none => none
      | some (key, node) =>
          if contains : node.next? = some next then
            some (Subtype.mk state (.loadNext state cell next node key found contains))
          else
            none
  | .release cell =>
      match removed : apiRemoveNode cell.id state.heap with
      | none => none
      | some heap =>
          some (Subtype.mk { state with heap := heap } (.release state cell heap removed))
  | .rngClose handle status =>
      if opened : state.openRng = some handle then
        some (Subtype.mk { state with openRng := none } (.close state handle status opened))
      else
        none
  | .stdoutWrite bytes returned =>
      if nonempty : bytes.isEmpty = false then
        match acceptedEq : acceptedPrefix bytes returned with
        | none => none
        | some accepted =>
            some (Subtype.mk { state with stdout := state.stdout ++ bytes.take accepted }
              (.stdoutWrite state bytes returned accepted (by simp [nonempty]) acceptedEq))
      else
        none

/-- Executable transition function obtained from the proof-producing checker. -/
def applyEvent? (state : ApiState) (event : Event) : Option ApiState :=
  (checkedStep state event).map Subtype.val

def replayChecked (state : ApiState) (events : List Event) :
    Option { final : ApiState // ApiTrace state events final } := by
  match events with
  | [] => exact some (Subtype.mk state (.nil state))
  | event :: rest =>
      match checkedStep state event with
      | none => exact none
      | some step =>
          match replayChecked step.1 rest with
          | none => exact none
          | some tail => exact some (Subtype.mk tail.1 (.cons step.2 tail.2))

def replayTrace (state : ApiState) : List Event -> Option ApiState
  | [] => some state
  | event :: rest =>
      match applyEvent? state event with
      | none => none
      | some next => replayTrace next rest

def ApiState.matchesRun (state : ApiState) (run : RunResult) : Bool :=
  state.heap == run.heap && state.openRng == run.openRng && state.stdout == run.stdout

structure VerifiedApiTrace (run : RunResult) where
  final : ApiState
  trace : ApiTrace ApiState.initial run.trace final
  agrees : final.matchesRun run = true

def checkApiTrace (run : RunResult) : Option (VerifiedApiTrace run) :=
  match replayChecked ApiState.initial run.trace with
  | none => none
  | some checked =>
      if agreement : checked.1.matchesRun run = true then
        some { final := checked.1, trace := checked.2, agrees := agreement }
      else
        none

def runHasValidApiTrace (run : RunResult) : Bool :=
  (checkApiTrace run).isSome

end Gnosis.Language
