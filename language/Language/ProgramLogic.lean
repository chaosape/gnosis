import Language.ApiCorrespondence
import Language.ApiSteps
import Libraries.Api.Composition

/-! Labeled control for the typed imperative program.

The authoritative transition relation is an SL clause program. It is coupled
to the existing service family so that an external instruction must consume
exactly one `Services.stepSlot` transition. This module defines no kernel
rule and does not depend on the executable interpreter.

The first fragment covers two example instructions,
initializing `head` to null and binding the result of `rngOpen` to `rng`. -/

namespace Gnosis.Language.ProgramLogic

open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot Template)
open Gnosis.Libraries
open Gnosis.Libraries.Object
open Gnosis.Libraries.Api
open Gnosis.Libraries.Services
open Gnosis.Language.ApiCode

abbrev ProgramEnv := List (Prod String Value)

def stringCode (value : String) : Data :=
  ApiCode.list natCode (value.toList.map Char.toNat)

def valueCode : Value -> Data
  | .unit => taggedCode 0 .leaf
  | .bool value => taggedCode 1 (taggedCode (if value then 1 else 0) .leaf)
  | .i32 value => taggedCode 2 (ApiCode.int32 value)
  | .i64 value => taggedCode 3 (ApiCode.int64 value)
  | .u32 value => taggedCode 4 (ApiCode.uint32 value)
  | .ptr value => taggedCode 5 (ApiCode.ptr value)
  | .draw value => taggedCode 6 (ApiCode.drawResult value)
  | .bytes value => taggedCode 7 (ApiCode.list ApiCode.byte value)

/-- Environment entries keep the source name next to the encoded value. -/
def envCode : ProgramEnv -> Data
  | [] => .leaf
  | (name, value) :: rest =>
      .fork (.fork (stringCode name) (valueCode value)) (envCode rest)

def runningOutcome : Data := .leaf

def runningCodeRaw (control env stateCode : Data) : Data :=
  .fork control (.fork env (.fork stateCode runningOutcome))

def runningCode (control env : Data) (state : ApiState) : Data :=
  runningCodeRaw control env (ApiCode.state state)

def transitionCode (before event after : Data) : Data :=
  .fork before (.fork event after)

def noEvent : Data := .leaf

def eventCode (event : Event) : Data := ApiCode.event event

def localNullControlRaw (name next : Data) : Data :=
  taggedCode 20 (.fork name next)

def localNullControl (name : String) (next : Data) : Data :=
  localNullControlRaw (stringCode name) next

def rngOpenControlRaw (name continuation : Data) : Data :=
  taggedCode 21 (.fork name continuation)

def rngOpenControl (name : String) (continuation : Data) : Data :=
  rngOpenControlRaw (stringCode name) continuation

def bindPtrNull (name value : Data) (env : Data) : Data :=
  .fork (.fork name (taggedCode 5 value)) env

def bindI32 (name value : Data) (env : Data) : Data :=
  .fork (.fork name (taggedCode 2 value)) env

def nonnegativeIntCode (magnitude : Data) : Data := .fork .leaf magnitude

def negativeIntCode (magnitude : Data) : Data :=
  .fork (.fork .leaf .leaf) magnitude

def openSuccessEventCode (magnitude : Data) : Data :=
  .fork .leaf (.fork (nonnegativeIntCode magnitude)
    (.fork .leaf (.fork .leaf magnitude)))

def openFailureEventCode (magnitude : Data) : Data :=
  .fork .leaf (.fork (negativeIntCode magnitude) .leaf)

protected def Body.tag {G : Scope} (n : Nat) (payload : Expr G) : Expr G :=
  Services.pair (Services.tagTerm n) payload

protected def Body.localNullControl {G : Scope}
    (name next : Expr G) : Expr G :=
  Body.tag 20 (Services.pair name next)

protected def Body.rngOpenControl {G : Scope}
    (name continuation : Expr G) : Expr G :=
  Body.tag 21 (Services.pair name continuation)

protected def Body.runningCode {G : Scope}
    (control env api : Expr G) : Expr G :=
  Services.pack4 control env api Services.leaf

protected def Body.bindPtrNull {G : Scope}
    (name value env : Expr G) : Expr G :=
  Services.cons (Services.pair name (Body.tag 5 value)) env

protected def Body.bindI32 {G : Scope}
    (name value env : Expr G) : Expr G :=
  Services.cons (Services.pair name (Body.tag 2 value)) env

def relations : Slots := Services.relations ++ [[U]]

def controlSlot : Slot relations [U] := Slots.right Services.relations .here

def serviceStepSlot : Slot relations [U] := Slots.left [[U]] Services.stepSlot

def exists4 {G : Scope}
    (body : Body relations (U :: U :: U :: U :: G)) : Body relations G :=
  Body.someValue (Body.someValue (Body.someValue (Body.someValue body)))

def exists6 {G : Scope}
    (body : Body relations (U :: U :: U :: U :: U :: U :: G)) :
    Body relations G :=
  Body.someValue <| Body.someValue <| Body.someValue <|
  Body.someValue <| Body.someValue <| Body.someValue body

def localNullBody : Body relations [U] :=
  exists4
    (Body.equal v4
      (Services.pack3
        (Body.runningCode (Body.localNullControl v3 v2) v1 v0)
        Services.leaf
        (Body.runningCode v2
          (Body.bindPtrNull v3 Services.leaf v1) v0)))

def rngOpenBody : Body relations [U] :=
  let success : Body relations [U] :=
    exists6
      (Body.both
        (Body.equal v6
          (Services.pack3
            (Body.runningCode (Body.rngOpenControl v5 v4) v3 v2)
            (Services.event 0
              (Services.pair
                (Services.nonnegativeInt v0)
                (Services.some (Services.nonnegativeInt v0))))
            (Body.runningCode v4
              (Body.bindI32 v5 (Services.nonnegativeInt v0) v3) v1)))
        (Body.call serviceStepSlot
          (Services.pack3 v2
            (Services.event 0
              (Services.pair
                (Services.nonnegativeInt v0)
                (Services.some (Services.nonnegativeInt v0))))
            v1)))
  let failure : Body relations [U] :=
    exists6
      (Body.both
        (Body.equal v6
          (Services.pack3
            (Body.runningCode (Body.rngOpenControl v5 v4) v3 v2)
            (Services.event 0
              (Services.pair
                (Services.negativeInt v0)
                Services.nil))
            (Body.runningCode v4
              (Body.bindI32 v5 (Services.negativeInt v0) v3) v1)))
        (Body.call serviceStepSlot
          (Services.pack3 v2
            (Services.event 0
              (Services.pair
                (Services.negativeInt v0)
                Services.nil))
            v1)))
  Body.either success failure

private def controlEquation {K : Scope} (index : Slot [[U]] K) :
    Body relations K :=
  match index with
  | .here => Body.either localNullBody rngOpenBody
  | .there impossible => nomatch impossible

def equation : {K : List (Ty signature.arity)} -> Slot relations K -> Body relations K := by
  intro K index
  exact Slots.join
    (fun i => (Services.program.body i).map (Slots.left [[U]]))
    controlEquation
    index

def program : Api.Program relations := { body := equation }

/-- The combined program preserves every original service query. -/
theorem preservesServices :
    Api.Preserves Services.program program (Slots.left [[U]]) := by
  intro K index
  change Slots.join
    (fun i => (Services.program.body i).map (Slots.left [[U]]))
    controlEquation (Slots.left [[U]] index) =
      (Services.program.body index).map (Slots.left [[U]])
  exact Slots.joinLeft _ _ index

theorem serviceStep_holds {data : Data}
    (run : Api.Holds Services.program Services.stepSlot data) :
    Api.Holds program serviceStepSlot data := by
  change Api.Run program (Api.single data)
    (program.body (Slots.left [[U]] Services.stepSlot))
  rw [preservesServices Services.stepSlot]
  exact Api.Run.map preservesServices run

theorem serviceStep_lower {data : Data}
    (run : Api.Holds program serviceStepSlot data) :
    Api.Holds Services.program Services.stepSlot data := by
  exact Api.inverse ((Api.transport (p := Services.program) (q := program)
    (f := Slots.left [[U]]) preservesServices Services.stepSlot data).mp
      (Api.forward run))

theorem int32_nonnegative {value : Int32} (positive : value >= 0) :
    ApiCode.int32 value = .fork .leaf (natCode value.toInt.natAbs) := by
  have signed : 0 <= value.toInt := by
    simpa [Int32.toInt_zero] using (Int32.le_iff_toInt_le.mp positive)
  have notNegative : Not (value.toInt < 0) := by omega
  simp [ApiCode.int32, notNegative]

theorem int32_negative {value : Int32} (negative : Not (value >= 0)) :
    ApiCode.int32 value = .fork (.fork .leaf .leaf) (natCode value.toInt.natAbs) := by
  have signed : value.toInt < 0 := by
    have no : Not ((0 : Int) <= value.toInt) := by
      intro le
      apply negative
      have same : (0 : Int32) <= value :=
        Int32.le_iff_toInt_le.mpr (by simpa [Int32.toInt_zero] using le)
      exact same
    omega
  simp [ApiCode.int32, signed]

private theorem openSuccessService (state : ApiState) (handle : Int32)
    (positive : handle >= 0) (closed : state.openRng = none) :
    Api.Holds Services.program Services.stepSlot
      (ApiCode.step state (.rngOpen handle (some handle))
        { state with openRng := some handle }) := by
  let magnitude := natCode handle.toInt.natAbs
  have shape : Api.Holds Services.program Services.openStepSlot
      (Services.triple (ApiCode.state state)
        (ApiCode.event (.rngOpen handle (some handle)))
        (ApiCode.state { state with openRng := some handle })) := by
    apply (Services.openShape (heap state.heap) (list natCode state.used)
      (natCode state.nextId) (option int32 state.openRng)
      (list byte state.stdout)
      (ApiCode.state { state with openRng := some handle })
      (ApiCode.int32 handle)
      (ApiCode.option int32 (some handle))).mpr
    apply Or.inl
    refine .intro magnitude (.intro ?_ (.intro ?_ (.intro ?_ ?_)))
    . simp [ApiCode.option, option, closed]
    . exact int32_nonnegative positive
    . simp [magnitude, ApiCode.option, int32_nonnegative positive]
    . simp [magnitude, ApiCode.state, ApiCode.pair, ApiCode.option, Services.state,
        int32_nonnegative positive]
  have raw : ApiCorrespondence.rawStep state
      (.rngOpen handle (some handle))
      (ApiCode.state { state with openRng := some handle }) := by
    simpa [ApiCorrespondence.rawStep, ApiCorrespondence.select,
      ApiCode.step, Services.triple] using shape
  exact (ApiCorrespondence.select_iff state (.rngOpen handle (some handle))
    (ApiCode.state { state with openRng := some handle })).mpr raw

private theorem openFailureService (state : ApiState) (handle : Int32)
    (negative : Not (handle >= 0)) (closed : state.openRng = none) :
    Api.Holds Services.program Services.stepSlot
      (ApiCode.step state (.rngOpen handle none) state) := by
  let magnitude := natCode handle.toInt.natAbs
  have shape : Api.Holds Services.program Services.openStepSlot
      (Services.triple (ApiCode.state state)
        (ApiCode.event (.rngOpen handle none)) (ApiCode.state state)) := by
    apply (Services.openShape (heap state.heap) (list natCode state.used)
      (natCode state.nextId) (option int32 state.openRng)
      (list byte state.stdout) (ApiCode.state state) (ApiCode.int32 handle)
      (ApiCode.option int32 none)).mpr
    apply Or.inr
    refine .intro magnitude (.intro ?_ (.intro ?_ (.intro ?_ ?_)))
    . simp [ApiCode.option, option, closed]
    . exact int32_negative negative
    . rfl
    . simp [ApiCode.state, ApiCode.pair, Services.state,
        ApiCode.option, closed]
  have raw : ApiCorrespondence.rawStep state (.rngOpen handle none)
      (ApiCode.state state) := by
    simpa [ApiCorrespondence.rawStep, ApiCorrespondence.select,
      ApiCode.step, Services.triple] using shape
  exact (ApiCorrespondence.select_iff state (.rngOpen handle none)
    (ApiCode.state state)).mpr raw

private theorem tagCode_eq_natCode (value : Nat) :
    tagCode value = natCode value := by
  induction value with
  | zero => rfl
  | succ value ih => simp [tagCode, natCode, ih]

theorem tagCode_injective {left right : Nat}
    (equal : tagCode left = tagCode right) : left = right :=
  ApiCode.natCode_injective (by simpa [tagCode_eq_natCode] using equal)

private theorem openSuccessEvent_magnitude {handle : Int32} {magnitude : Data}
    (positive : handle >= 0)
    (equal : eventCode (.rngOpen handle (some handle)) =
      openSuccessEventCode magnitude) :
    natCode handle.toInt.natAbs = magnitude := by
  rw [eventCode, ApiCode.event, int32_nonnegative positive] at equal
  have fields : natCode handle.toInt.natAbs = magnitude /\
      ApiCode.int32 handle = .fork .leaf magnitude :=
    by simpa [ApiCode.option, option, openSuccessEventCode,
      nonnegativeIntCode, Data.fork.injEq, and_assoc] using equal
  exact fields.1

private theorem openFailureEvent_magnitude {handle : Int32} {magnitude : Data}
    (negative : Not (handle >= 0))
    (equal : eventCode (.rngOpen handle none) =
      openFailureEventCode magnitude) :
    natCode handle.toInt.natAbs = magnitude := by
  rw [eventCode, ApiCode.event, int32_negative negative] at equal
  simpa [ApiCode.option, option, openFailureEventCode,
    negativeIntCode, Data.fork.injEq, and_assoc] using equal

private theorem successEvent_not_openFailure {handle : Int32}
    {magnitude : Data} (positive : handle >= 0) :
    Not (eventCode (.rngOpen handle (some handle)) =
      openFailureEventCode magnitude) := by
  intro equal
  rw [eventCode, ApiCode.event, int32_nonnegative positive] at equal
  simp [ApiCode.option, option, openFailureEventCode,
    negativeIntCode] at equal

private theorem failureEvent_not_openSuccess {handle : Int32}
    {magnitude : Data} (negative : Not (handle >= 0)) :
    Not (eventCode (.rngOpen handle none) = openSuccessEventCode magnitude) := by
  intro equal
  rw [eventCode, ApiCode.event, int32_negative negative] at equal
  simp [ApiCode.option, option, openSuccessEventCode,
    nonnegativeIntCode] at equal

private theorem rngOpenSuccessService_inverse (state : ApiState) (handle : Int32)
    (after : Data) (positive : handle >= 0)
    (run : Api.Holds Services.program Services.stepSlot
      (Services.triple (ApiCode.state state)
        (ApiCode.event (.rngOpen handle (some handle))) after)) :
    state.openRng = none /\
      after = ApiCode.state { state with openRng := some handle } := by
  have raw : ApiCorrespondence.rawStep state
      (.rngOpen handle (some handle)) after :=
    (ApiCorrespondence.select_iff state (.rngOpen handle (some handle)) after).mp run
  have openHolds : Api.Holds Services.program Services.openStepSlot
      (Services.triple (ApiCode.state state)
        (taggedCode 0 (.fork (ApiCode.int32 handle)
          (ApiCode.option int32 (some handle)))) after) := by
    simpa [ApiCorrespondence.rawStep, ApiCorrespondence.select,
      ApiCode.event, taggedCode, tagCode, Services.triple] using raw
  have shape := (Services.openShape (heap state.heap) (list natCode state.used)
      (natCode state.nextId) (option int32 state.openRng)
      (list byte state.stdout) after (ApiCode.int32 handle)
      (ApiCode.option int32 (some handle))).mp openHolds
  rcases shape with ok | failed
  . cases ok with
    | intro magnitude ok =>
    let closedCode := ok.1
    let valueCode := ok.2.1
    let optionCode := ok.2.2.1
    let target := ok.2.2.2
    have closed : state.openRng = none :=
      ApiCode.option_injective ApiCode.int32_injective (by
        simpa [ApiCode.option, option] using closedCode)
    have value : ApiCode.int32 handle = .fork .leaf magnitude := valueCode
    rw [int32_nonnegative positive] at value
    have magnitudeEq : natCode handle.toInt.natAbs = magnitude :=
      (ApiCode.pair_injective value).2
    constructor
    . exact closed
    . rw [target]
      simp [magnitudeEq, int32_nonnegative positive,
        ApiCode.state, ApiCode.pair, ApiCode.option,
        option, Services.state]
  . cases failed with
    | intro magnitude failed =>
    let valueCode := failed.2.1
    rw [int32_nonnegative positive] at valueCode
    simp at valueCode

private theorem rngOpenFailureService_inverse (state : ApiState) (handle : Int32)
    (after : Data) (negative : Not (handle >= 0))
    (run : Api.Holds Services.program Services.stepSlot
      (Services.triple (ApiCode.state state)
        (ApiCode.event (.rngOpen handle none)) after)) :
    state.openRng = none /\ after = ApiCode.state state := by
  have raw : ApiCorrespondence.rawStep state (.rngOpen handle none) after :=
    (ApiCorrespondence.select_iff state (.rngOpen handle none) after).mp run
  have openHolds : Api.Holds Services.program Services.openStepSlot
      (Services.triple (ApiCode.state state)
        (taggedCode 0 (.fork (ApiCode.int32 handle)
          (ApiCode.option int32 none))) after) := by
    simpa [ApiCorrespondence.rawStep, ApiCorrespondence.select,
      ApiCode.event, taggedCode, tagCode, Services.triple] using raw
  have shape := (Services.openShape (heap state.heap) (list natCode state.used)
      (natCode state.nextId) (option int32 state.openRng)
      (list byte state.stdout) after (ApiCode.int32 handle)
      (ApiCode.option int32 none)).mp openHolds
  rcases shape with ok | failed
  . cases ok with
    | intro magnitude ok =>
    let valueCode := ok.2.1
    rw [int32_negative negative] at valueCode
    simp at valueCode
  . cases failed with
    | intro magnitude failed =>
    let closedCode := failed.1
    let valueCode := failed.2.1
    let target := failed.2.2.2
    have closed : state.openRng = none :=
      ApiCode.option_injective ApiCode.int32_injective (by
        simpa [ApiCode.option, option] using closedCode)
    rw [int32_negative negative] at valueCode
    have magnitudeEq : natCode handle.toInt.natAbs = magnitude :=
      (ApiCode.pair_injective valueCode).2
    constructor
    . exact closed
    . rw [target]
      simp [closed, ApiCode.state, ApiCode.pair, ApiCode.option,
        option, Services.state]

theorem program_control :
    program.body controlSlot = Body.either localNullBody rngOpenBody := by
  change Slots.join
    (fun i => (Services.program.body i).map (Slots.left [[U]]))
    controlEquation (Slots.right Services.relations .here) = _
  exact Slots.joinRight _ _ .here

private theorem localNull_run (name : String) (next env : Data) (state : ApiState) :
    Api.Run program (Api.single (transitionCode
      (runningCode (localNullControl name next) env state) noEvent
      (runningCode next (bindPtrNull (stringCode name) .leaf env) state)))
      (Body.either localNullBody rngOpenBody) := by
  apply Api.Run.left
  apply Api.Run.witness (stringCode name)
  apply Api.Run.witness next
  apply Api.Run.witness env
  apply Api.Run.witness (ApiCode.state state)
  apply Api.Run.equal
  simp [Api.bind, Api.single, Api.Expr.get, Api.Expr.getLit, v0, v1, v2, v3, v4,
    Services.pack3, Services.pack4, Services.pair, Services.fork,
    Services.leaf, Services.cons, Services.quote,
    Body.runningCode, runningCode, runningCodeRaw,
    Body.localNullControl, Body.tag, Services.tagTerm, localNullControl,
    localNullControlRaw,
    Body.bindPtrNull, bindPtrNull, noEvent, stringCode, runningOutcome,
    taggedCode, ApiCode.state, transitionCode]

theorem localNull_forward (name : String) (next env : Data) (state : ApiState) :
    Api.Holds program controlSlot (transitionCode
      (runningCode (localNullControl name next) env state) noEvent
      (runningCode next (bindPtrNull (stringCode name) .leaf env) state)) := by
  unfold Api.Holds
  rw [program_control]
  exact localNull_run name next env state

/-- The typed meaning of the control relation for the first two instructions.
The SL program above remains authoritative; this relation records its intended
mathematical content and is proved equivalent to the clause query below. -/
inductive ControlStep : Data -> Data -> Data -> Prop where
  | localNull (name : String) (next env : Data) (state : ApiState) :
      ControlStep
        (runningCode (localNullControl name next) env state)
        noEvent
        (runningCode next (bindPtrNull (stringCode name) .leaf env) state)
  | rngOpenSuccess (name : String) (continuation env : Data)
      (state : ApiState) (handle : Int32) (positive : handle >= 0)
      (closed : state.openRng = none) :
      ControlStep
        (runningCode (rngOpenControl name continuation) env state)
        (eventCode (.rngOpen handle (some handle)))
        (runningCode continuation
          (bindI32 (stringCode name) (ApiCode.int32 handle) env)
          { state with openRng := some handle })
  | rngOpenFailure (name : String) (continuation env : Data)
      (state : ApiState) (handle : Int32) (negative : Not (handle >= 0))
      (closed : state.openRng = none) :
      ControlStep
        (runningCode (rngOpenControl name continuation) env state)
        (eventCode (.rngOpen handle none))
        (runningCode continuation
          (bindI32 (stringCode name) (ApiCode.int32 handle) env) state)

private theorem rngOpenSuccess_run (name : String) (continuation env : Data)
    (state : ApiState) (handle : Int32) (positive : handle >= 0)
    (closed : state.openRng = none) :
    Api.Run program (Api.single (transitionCode
      (runningCode (rngOpenControl name continuation) env state)
      (eventCode (.rngOpen handle (some handle)))
      (runningCode continuation
        (bindI32 (stringCode name) (ApiCode.int32 handle) env)
        { state with openRng := some handle })))
      (Body.either localNullBody rngOpenBody) := by
  apply Api.Run.right
  dsimp [rngOpenBody]
  apply Api.Run.left
  apply Api.Run.witness (stringCode name)
  apply Api.Run.witness continuation
  apply Api.Run.witness env
  apply Api.Run.witness (ApiCode.state state)
  apply Api.Run.witness (ApiCode.state { state with openRng := some handle })
  apply Api.Run.witness (natCode handle.toInt.natAbs)
  apply Api.Run.both
  . apply Api.Run.equal
    simp [Api.bind, Api.single, Api.Expr.get, Api.Expr.getLit,
      v0, v1, v2, v3, v4, v5, v6,
      Services.pack3, Services.pack4, Services.pair, Services.fork,
      Services.leaf, Services.cons, Services.some, Services.quote,
      Services.event, Services.nonnegativeInt, Services.tagTerm,
      Body.runningCode, runningCode, runningCodeRaw,
      Body.rngOpenControl, Body.tag,
      rngOpenControl, rngOpenControlRaw, Body.bindI32, bindI32, ApiCode.state,
      ApiCode.pair, ApiCode.event, ApiCode.option, eventCode,
      stringCode, transitionCode, runningOutcome, taggedCode, tagCode,
      int32_nonnegative positive]
  . apply Api.Run.call
    simp [Api.single, Api.bind, Api.Expr.get, Api.Expr.getLit,
      v0, v1, v2, Services.pack3, Services.pair,
      Services.fork, Services.leaf, Services.some,
      Services.quote, Services.event, Services.nonnegativeInt,
      Services.tagTerm, tagCode, int32_nonnegative positive]
    rw [<- Api.single]
    apply serviceStep_holds
    simpa [ApiCode.step, ApiCode.pair, ApiCode.event, ApiCode.option,
      Services.triple, taggedCode, tagCode,
      int32_nonnegative positive] using
        openSuccessService state handle positive closed

private theorem rngOpenFailure_run (name : String) (continuation env : Data)
    (state : ApiState) (handle : Int32) (negative : Not (handle >= 0))
    (closed : state.openRng = none) :
    Api.Run program (Api.single (transitionCode
      (runningCode (rngOpenControl name continuation) env state)
      (eventCode (.rngOpen handle none))
      (runningCode continuation
        (bindI32 (stringCode name) (ApiCode.int32 handle) env) state)))
      (Body.either localNullBody rngOpenBody) := by
  apply Api.Run.right
  dsimp [rngOpenBody]
  apply Api.Run.right
  apply Api.Run.witness (stringCode name)
  apply Api.Run.witness continuation
  apply Api.Run.witness env
  apply Api.Run.witness (ApiCode.state state)
  apply Api.Run.witness (ApiCode.state state)
  apply Api.Run.witness (natCode handle.toInt.natAbs)
  apply Api.Run.both
  . apply Api.Run.equal
    simp [Api.bind, Api.single, Api.Expr.get, Api.Expr.getLit,
      v0, v1, v2, v3, v4, v5, v6,
      Services.pack3, Services.pack4, Services.pair, Services.fork,
      Services.leaf, Services.cons, Services.quote,
      Services.event, Services.negativeInt, Services.tagTerm, Services.nil,
      Body.runningCode, runningCode, runningCodeRaw,
      Body.rngOpenControl, Body.tag,
      rngOpenControl, rngOpenControlRaw, Body.bindI32, bindI32, ApiCode.state,
      ApiCode.pair, ApiCode.event, ApiCode.option, eventCode,
      stringCode, transitionCode, runningOutcome, taggedCode, tagCode,
      int32_negative negative]
  . apply Api.Run.call
    simp [Api.single, Api.bind, Api.Expr.get, Api.Expr.getLit,
      v0, v1, v2,
      Services.pack3, Services.pair, Services.fork, Services.leaf,
      Services.quote, Services.event, Services.negativeInt,
      Services.tagTerm, Services.nil, tagCode,
      int32_negative negative]
    rw [<- Api.single]
    apply serviceStep_holds
    simpa [ApiCode.step, ApiCode.pair, ApiCode.event, ApiCode.option,
      Services.triple, taggedCode, tagCode, int32_negative negative] using
        openFailureService state handle negative closed

theorem control_forward {before event after : Data}
    (step : ControlStep before event after) :
    Api.Holds program controlSlot (transitionCode before event after) := by
  cases step with
  | localNull name next env state => exact localNull_forward name next env state
  | rngOpenSuccess name continuation env state handle positive closed =>
      unfold Api.Holds
      rw [program_control]
      exact rngOpenSuccess_run name continuation env state handle positive closed
  | rngOpenFailure name continuation env state handle negative closed =>
      unfold Api.Holds
      rw [program_control]
      exact rngOpenFailure_run name continuation env state handle negative closed

private theorem transitionCode_fields {leftBefore leftEvent leftAfter
    rightBefore rightEvent rightAfter : Data}
    (equal : transitionCode leftBefore leftEvent leftAfter =
      transitionCode rightBefore rightEvent rightAfter) :
    leftBefore = rightBefore /\ leftEvent = rightEvent /\ leftAfter = rightAfter := by
  simpa [transitionCode, Data.fork.injEq, and_assoc] using equal

private theorem runningCode_fields {leftControl leftEnv leftStateCode
    rightControl rightEnv rightStateCode}
    (equal : runningCodeRaw leftControl leftEnv leftStateCode =
      runningCodeRaw rightControl rightEnv rightStateCode) :
    leftControl = rightControl /\ leftEnv = rightEnv /\
      leftStateCode = rightStateCode := by
  simpa [runningCodeRaw, runningOutcome, Data.fork.injEq, and_assoc] using equal

private theorem localNullControlRaw_fields {leftName rightName
    leftNext rightNext : Data}
    (equal : localNullControlRaw leftName leftNext =
      localNullControlRaw rightName rightNext) :
    leftName = rightName /\ leftNext = rightNext := by
  simpa [localNullControlRaw, taggedCode, Data.fork.injEq, and_assoc] using equal

private theorem rngOpenControlRaw_fields {leftName rightName
    leftContinuation rightContinuation : Data}
    (equal : rngOpenControlRaw leftName leftContinuation =
      rngOpenControlRaw rightName rightContinuation) :
    leftName = rightName /\ leftContinuation = rightContinuation := by
  simpa [rngOpenControlRaw, taggedCode, Data.fork.injEq, and_assoc] using equal

private theorem localNullRaw_not_rngOpenRaw {leftName leftNext
    rightName rightContinuation : Data} :
    Not (localNullControlRaw leftName leftNext =
      rngOpenControlRaw rightName rightContinuation) := by
  intro equal
  have tags : tagCode 20 = tagCode 21 := by
    have components : tagCode 20 = tagCode 21 /\
        (leftName, leftNext) = (rightName, rightContinuation) :=
      by
        simpa [localNullControlRaw, rngOpenControlRaw, taggedCode,
          Data.fork.injEq] using equal
    exact components.1
  have numbered := tagCode_injective tags
  omega

private theorem localNull_inverse (name : String) (next env : Data)
    (state : ApiState) (marker after : Data)
    (run : Api.Holds program controlSlot (transitionCode
      (runningCode (localNullControl name next) env state) marker after)) :
    marker = noEvent /\ after =
      runningCode next (bindPtrNull (stringCode name) .leaf env) state := by
  change Api.Run program
    (Api.single (transitionCode
      (runningCode (localNullControl name next) env state) marker after))
    (program.body controlSlot) at run
  rw [program_control] at run
  rw [Api.Run.choice] at run
  cases run with
  | inl localRun =>
      simp only [localNullBody, exists4, Api.Run.existsValue] at localRun
      let nameData := localRun.choose
      let afterName := localRun.choose_spec
      let nextData := afterName.choose
      let afterNext := afterName.choose_spec
      let envData := afterNext.choose
      let afterEnv := afterNext.choose_spec
      let stateData := afterEnv.choose
      let localTest := afterEnv.choose_spec
      have direct := Api.Run.test.mp localTest
      have equal : transitionCode
          (runningCode (localNullControl name next) env state) marker after =
          transitionCode
            (runningCodeRaw (localNullControlRaw nameData nextData)
              envData stateData)
            noEvent
            (runningCodeRaw nextData
              (bindPtrNull nameData .leaf envData) stateData) := by
        simp only [Api.bind, Api.Expr.get, Api.Expr.getLit,
          v0, v1, v2, v3, v4, Services.pack3, Services.pack4,
          Services.pair, Services.fork, Services.leaf,
          Services.quote, Body.runningCode, runningCode, runningCodeRaw,
          Body.localNullControl, Body.tag, Services.tagTerm,
          runningOutcome, tagCode,
          ApiCode.state, transitionCode] at direct
        exact direct
      let transitionFields := transitionCode_fields equal
      let beforeEq := transitionFields.1
      let markerEq := transitionFields.2.1
      let afterEq := transitionFields.2.2
      let runningFields := runningCode_fields beforeEq
      let controlEq := runningFields.1
      let envEq := runningFields.2.1
      let stateCodeEq := runningFields.2.2
      let controlFields := localNullControlRaw_fields controlEq
      let nameEq := controlFields.1
      let nextEq := controlFields.2
      have stateEq : stateData = ApiCode.state state := stateCodeEq.symm
      have canonicalAfter :
          runningCodeRaw nextData (bindPtrNull nameData .leaf envData) stateData =
          runningCode next (bindPtrNull (stringCode name) .leaf env) state := by
        simp [runningCode, runningCodeRaw, runningOutcome, bindPtrNull, taggedCode,
          nameEq, nextEq, envEq, stateEq]
      have afterCanonical : after = runningCode next
          (bindPtrNull (stringCode name) .leaf env) state := by
        rw [afterEq, canonicalAfter]
      exact And.intro markerEq afterCanonical
  | inr rng =>
      dsimp [rngOpenBody] at rng
      rw [Api.Run.choice] at rng
      cases rng with
      | inl success =>
          simp only [exists6, Api.Run.existsValue] at success
          let nameData := success.choose
          let afterName := success.choose_spec
          let contData := afterName.choose
          let afterCont := afterName.choose_spec
          let envData := afterCont.choose
          let afterEnv := afterCont.choose_spec
          let stateData := afterEnv.choose
          let afterState := afterEnv.choose_spec
          let stateNextData := afterState.choose
          let afterStateNext := afterState.choose_spec
          let magnitude := afterStateNext.choose
          let both := afterStateNext.choose_spec
          rw [Api.Run.pair] at both
          have direct := Api.Run.test.mp both.1
          have equal : transitionCode
              (runningCode (localNullControl name next) env state) marker after =
              transitionCode
                (runningCodeRaw (rngOpenControlRaw nameData contData)
                  envData stateData)
                (openSuccessEventCode magnitude)
                (runningCodeRaw contData
                  (bindI32 nameData (nonnegativeIntCode magnitude) envData)
                  stateNextData) := by
            simp only [Api.bind, Api.Expr.get, Api.Expr.getLit,
              v0, v1, v2, v3, v4, v5, v6, Services.pack3,
              Services.pack4, Services.pair, Services.fork,
              Services.leaf, Services.some, Services.quote,
              Services.event, Services.nonnegativeInt, Services.tagTerm,
              Body.runningCode, runningCode, runningCodeRaw,
              Body.tag,
              Body.bindI32,
              runningOutcome, tagCode, ApiCode.state,
              transitionCode] at direct
            exact direct
          have beforeEq := (transitionCode_fields equal).1
          have controlEq := (runningCode_fields beforeEq).1
          exact False.elim (localNullRaw_not_rngOpenRaw (by
            simpa [localNullControl, rngOpenControl] using controlEq))
      | inr failure =>
          simp only [exists6, Api.Run.existsValue] at failure
          let nameData := failure.choose
          let afterName := failure.choose_spec
          let contData := afterName.choose
          let afterCont := afterName.choose_spec
          let envData := afterCont.choose
          let afterEnv := afterCont.choose_spec
          let stateData := afterEnv.choose
          let afterState := afterEnv.choose_spec
          let stateNextData := afterState.choose
          let afterStateNext := afterState.choose_spec
          let magnitude := afterStateNext.choose
          let both := afterStateNext.choose_spec
          rw [Api.Run.pair] at both
          have direct := Api.Run.test.mp both.1
          have equal : transitionCode
              (runningCode (localNullControl name next) env state) marker after =
              transitionCode
                (runningCodeRaw (rngOpenControlRaw nameData contData)
                  envData stateData)
                (openFailureEventCode magnitude)
                (runningCodeRaw contData
                  (bindI32 nameData (negativeIntCode magnitude) envData)
                  stateNextData) := by
            simp only [Api.bind, Api.Expr.get, Api.Expr.getLit,
              v0, v1, v2, v3, v4, v5, v6, Services.pack3,
              Services.pack4, Services.pair, Services.fork,
              Services.leaf, Services.nil, Services.quote,
              Services.event, Services.negativeInt, Services.tagTerm,
              Body.runningCode, runningCode, runningCodeRaw,
              Body.tag,
              Body.bindI32,
              runningOutcome, tagCode, ApiCode.state,
              transitionCode] at direct
            exact direct
          have beforeEq := (transitionCode_fields equal).1
          have controlEq := (runningCode_fields beforeEq).1
          exact False.elim (localNullRaw_not_rngOpenRaw (by
            simpa [localNullControl, rngOpenControl] using controlEq))

private theorem rngOpenSuccess_inverse (name : String)
    (continuation env : Data) (state : ApiState) (handle : Int32)
    (after : Data) (positive : handle >= 0)
    (run : Api.Holds program controlSlot (transitionCode
      (runningCode (rngOpenControl name continuation) env state)
      (eventCode (.rngOpen handle (some handle))) after)) :
    exists next : ApiState,
      after = runningCode continuation
        (bindI32 (stringCode name) (ApiCode.int32 handle) env) next /\
      ApiStep state (.rngOpen handle (some handle)) next := by
  change Api.Run program
    (Api.single (transitionCode
      (runningCode (rngOpenControl name continuation) env state)
      (eventCode (.rngOpen handle (some handle))) after))
    (program.body controlSlot) at run
  rw [program_control] at run
  rw [Api.Run.choice] at run
  cases run with
  | inl localRun =>
      simp only [localNullBody, exists4, Api.Run.existsValue] at localRun
      let nameData := localRun.choose
      let afterName := localRun.choose_spec
      let nextData := afterName.choose
      let afterNext := afterName.choose_spec
      let envData := afterNext.choose
      let afterEnv := afterNext.choose_spec
      let stateData := afterEnv.choose
      let localTest := afterEnv.choose_spec
      have direct := Api.Run.test.mp localTest
      have equal : transitionCode
          (runningCode (rngOpenControl name continuation) env state)
          (eventCode (.rngOpen handle (some handle))) after =
          transitionCode
            (runningCodeRaw (localNullControlRaw nameData nextData)
              envData stateData)
            noEvent
            (runningCodeRaw nextData
              (bindPtrNull nameData .leaf envData) stateData) := by
        simp only [Api.bind, Api.Expr.get, Api.Expr.getLit,
          v0, v1, v2, v3, v4, Services.pack3, Services.pack4,
          Services.pair, Services.fork, Services.leaf,
          Services.quote, Body.runningCode, runningCode, runningCodeRaw,
          Body.localNullControl, Body.tag, Services.tagTerm,
          runningOutcome, tagCode,
          ApiCode.state, transitionCode] at direct
        exact direct
      have beforeEq := (transitionCode_fields equal).1
      have controlEq := (runningCode_fields beforeEq).1
      have reversed : localNullControlRaw nameData nextData =
          rngOpenControlRaw (stringCode name) continuation :=
        by simpa [rngOpenControl] using controlEq.symm
      exact False.elim (localNullRaw_not_rngOpenRaw reversed)
  | inr rng =>
      dsimp [rngOpenBody] at rng
      rw [Api.Run.choice] at rng
      cases rng with
      | inl success =>
          simp only [exists6, Api.Run.existsValue] at success
          let nameData := success.choose
          let afterName := success.choose_spec
          let contData := afterName.choose
          let afterCont := afterName.choose_spec
          let envData := afterCont.choose
          let afterEnv := afterCont.choose_spec
          let stateData := afterEnv.choose
          let afterState := afterEnv.choose_spec
          let stateNextData := afterState.choose
          let afterStateNext := afterState.choose_spec
          let magnitude := afterStateNext.choose
          let both := afterStateNext.choose_spec
          rw [Api.Run.pair] at both
          have direct := Api.Run.test.mp both.1
          have equal : transitionCode
              (runningCode (rngOpenControl name continuation) env state)
              (eventCode (.rngOpen handle (some handle))) after =
              transitionCode
                (runningCodeRaw (rngOpenControlRaw nameData contData)
                  envData stateData)
                (openSuccessEventCode magnitude)
                (runningCodeRaw contData
                  (bindI32 nameData (nonnegativeIntCode magnitude) envData)
                  stateNextData) := by
            simp only [Api.bind, Api.Expr.get, Api.Expr.getLit,
              v0, v1, v2, v3, v4, v5, v6, Services.pack3,
              Services.pack4, Services.pair, Services.fork,
              Services.leaf, Services.some, Services.quote,
              Services.event, Services.nonnegativeInt, Services.tagTerm,
              Body.runningCode, runningCode, runningCodeRaw, Body.tag,
              Body.bindI32, runningOutcome, tagCode, ApiCode.state,
              transitionCode] at direct
            exact direct
          let transitionFields := transitionCode_fields equal
          let beforeEq := transitionFields.1
          let eventEq := transitionFields.2.1
          let afterEq := transitionFields.2.2
          let runningFields := runningCode_fields beforeEq
          let controlEq := runningFields.1
          let envEq := runningFields.2.1
          let stateCodeEq := runningFields.2.2
          have controlRaw : rngOpenControlRaw (stringCode name) continuation =
              rngOpenControlRaw nameData contData :=
            by simpa [rngOpenControl] using controlEq
          let controlFields := rngOpenControlRaw_fields controlRaw
          let nameEq := controlFields.1
          let contEq := controlFields.2
          have magnitudeEq := openSuccessEvent_magnitude positive eventEq
          have serviceProgram : Api.Holds program serviceStepSlot
              (Services.triple stateData (openSuccessEventCode magnitude)
                stateNextData) := by
            have invoked := Api.Run.invoke.mp both.2
            simpa [stateData, stateNextData, magnitude,
              Api.bind, Api.Expr.get, Api.Expr.getLit,
              v0, v1, v2, Services.pack3, Services.pair, Services.fork,
              Services.leaf, Services.some, Services.quote,
              Services.event, Services.nonnegativeInt, Services.tagTerm,
              Body.bindI32, taggedCode, tagCode,
              ApiCode.state, openSuccessEventCode, nonnegativeIntCode,
              Services.triple] using invoked
          have service := serviceStep_lower serviceProgram
          rw [<- stateCodeEq, <- eventEq] at service
          have serviceResult := rngOpenSuccessService_inverse state handle
            stateNextData positive service
          let closed := serviceResult.1
          let nextEq := serviceResult.2
          have canonicalAfter :
              runningCodeRaw contData
                  (bindI32 nameData (nonnegativeIntCode magnitude) envData)
                  stateNextData =
                runningCode continuation
                  (bindI32 (stringCode name) (ApiCode.int32 handle) env)
                  { state with openRng := some handle } := by
            rw [nextEq]
            simp [runningCode, runningCodeRaw, bindI32,
              nonnegativeIntCode, contEq, nameEq, envEq, magnitudeEq,
              int32_nonnegative positive]
          have afterCanonical : after = runningCode continuation
              (bindI32 (stringCode name) (ApiCode.int32 handle) env)
              { state with openRng := some handle } := by
            rw [afterEq, canonicalAfter]
          exact Exists.intro
            { state with openRng := some handle }
            (And.intro afterCanonical
              (ApiStep.openSuccess state handle positive closed))
      | inr failure =>
          simp only [exists6, Api.Run.existsValue] at failure
          let nameData := failure.choose
          let afterName := failure.choose_spec
          let contData := afterName.choose
          let afterCont := afterName.choose_spec
          let envData := afterCont.choose
          let afterEnv := afterCont.choose_spec
          let stateData := afterEnv.choose
          let afterState := afterEnv.choose_spec
          let stateNextData := afterState.choose
          let afterStateNext := afterState.choose_spec
          let magnitude := afterStateNext.choose
          let both := afterStateNext.choose_spec
          rw [Api.Run.pair] at both
          have direct := Api.Run.test.mp both.1
          have equal : transitionCode
              (runningCode (rngOpenControl name continuation) env state)
              (eventCode (.rngOpen handle (some handle))) after =
              transitionCode
                (runningCodeRaw (rngOpenControlRaw nameData contData)
                  envData stateData)
                (openFailureEventCode magnitude)
                (runningCodeRaw contData
                  (bindI32 nameData (negativeIntCode magnitude) envData)
                  stateNextData) := by
            simp only [Api.bind, Api.Expr.get, Api.Expr.getLit,
              v0, v1, v2, v3, v4, v5, v6, Services.pack3,
              Services.pack4, Services.pair, Services.fork,
              Services.leaf, Services.nil, Services.quote,
              Services.event, Services.negativeInt, Services.tagTerm,
              Body.runningCode, runningCode, runningCodeRaw, Body.tag,
              Body.bindI32, runningOutcome, tagCode, ApiCode.state,
              transitionCode] at direct
            exact direct
          have eventEq := (transitionCode_fields equal).2.1
          exact False.elim (successEvent_not_openFailure positive eventEq)

private theorem rngOpenFailure_inverse (name : String)
    (continuation env : Data) (state : ApiState) (handle : Int32)
    (after : Data) (negative : Not (handle >= 0))
    (run : Api.Holds program controlSlot (transitionCode
      (runningCode (rngOpenControl name continuation) env state)
      (eventCode (.rngOpen handle none)) after)) :
    exists next : ApiState,
      after = runningCode continuation
        (bindI32 (stringCode name) (ApiCode.int32 handle) env) next /\
      ApiStep state (.rngOpen handle none) next := by
  change Api.Run program
    (Api.single (transitionCode
      (runningCode (rngOpenControl name continuation) env state)
      (eventCode (.rngOpen handle none)) after))
    (program.body controlSlot) at run
  rw [program_control] at run
  rw [Api.Run.choice] at run
  cases run with
  | inl localRun =>
      simp only [localNullBody, exists4, Api.Run.existsValue] at localRun
      let nameData := localRun.choose
      let afterName := localRun.choose_spec
      let nextData := afterName.choose
      let afterNext := afterName.choose_spec
      let envData := afterNext.choose
      let afterEnv := afterNext.choose_spec
      let stateData := afterEnv.choose
      let localTest := afterEnv.choose_spec
      have direct := Api.Run.test.mp localTest
      have equal : transitionCode
          (runningCode (rngOpenControl name continuation) env state)
          (eventCode (.rngOpen handle none)) after =
          transitionCode
            (runningCodeRaw (localNullControlRaw nameData nextData)
              envData stateData)
            noEvent
            (runningCodeRaw nextData
              (bindPtrNull nameData .leaf envData) stateData) := by
        simp only [Api.bind, Api.Expr.get, Api.Expr.getLit,
          v0, v1, v2, v3, v4, Services.pack3, Services.pack4,
          Services.pair, Services.fork, Services.leaf,
          Services.quote, Body.runningCode, runningCode, runningCodeRaw,
          Body.localNullControl, Body.tag, Services.tagTerm,
          runningOutcome, tagCode,
          ApiCode.state, transitionCode] at direct
        exact direct
      have beforeEq := (transitionCode_fields equal).1
      have controlEq := (runningCode_fields beforeEq).1
      have reversed : localNullControlRaw nameData nextData =
          rngOpenControlRaw (stringCode name) continuation :=
        by simpa [rngOpenControl] using controlEq.symm
      exact False.elim (localNullRaw_not_rngOpenRaw reversed)
  | inr rng =>
      dsimp [rngOpenBody] at rng
      rw [Api.Run.choice] at rng
      cases rng with
      | inl success =>
          simp only [exists6, Api.Run.existsValue] at success
          let nameData := success.choose
          let afterName := success.choose_spec
          let contData := afterName.choose
          let afterCont := afterName.choose_spec
          let envData := afterCont.choose
          let afterEnv := afterCont.choose_spec
          let stateData := afterEnv.choose
          let afterState := afterEnv.choose_spec
          let stateNextData := afterState.choose
          let afterStateNext := afterState.choose_spec
          let magnitude := afterStateNext.choose
          let both := afterStateNext.choose_spec
          rw [Api.Run.pair] at both
          have direct := Api.Run.test.mp both.1
          have equal : transitionCode
              (runningCode (rngOpenControl name continuation) env state)
              (eventCode (.rngOpen handle none)) after =
              transitionCode
                (runningCodeRaw (rngOpenControlRaw nameData contData)
                  envData stateData)
                (openSuccessEventCode magnitude)
                (runningCodeRaw contData
                  (bindI32 nameData (nonnegativeIntCode magnitude) envData)
                  stateNextData) := by
            simp only [Api.bind, Api.Expr.get, Api.Expr.getLit,
              v0, v1, v2, v3, v4, v5, v6, Services.pack3,
              Services.pack4, Services.pair, Services.fork,
              Services.leaf, Services.some, Services.quote,
              Services.event, Services.nonnegativeInt, Services.tagTerm,
              Body.runningCode, runningCode, runningCodeRaw, Body.tag,
              Body.bindI32, runningOutcome, tagCode, ApiCode.state,
              transitionCode] at direct
            exact direct
          have eventEq := (transitionCode_fields equal).2.1
          exact False.elim (failureEvent_not_openSuccess negative eventEq)
      | inr failure =>
          simp only [exists6, Api.Run.existsValue] at failure
          let nameData := failure.choose
          let afterName := failure.choose_spec
          let contData := afterName.choose
          let afterCont := afterName.choose_spec
          let envData := afterCont.choose
          let afterEnv := afterCont.choose_spec
          let stateData := afterEnv.choose
          let afterState := afterEnv.choose_spec
          let stateNextData := afterState.choose
          let afterStateNext := afterState.choose_spec
          let magnitude := afterStateNext.choose
          let both := afterStateNext.choose_spec
          rw [Api.Run.pair] at both
          have direct := Api.Run.test.mp both.1
          have equal : transitionCode
              (runningCode (rngOpenControl name continuation) env state)
              (eventCode (.rngOpen handle none)) after =
              transitionCode
                (runningCodeRaw (rngOpenControlRaw nameData contData)
                  envData stateData)
                (openFailureEventCode magnitude)
                (runningCodeRaw contData
                  (bindI32 nameData (negativeIntCode magnitude) envData)
                  stateNextData) := by
            simp only [Api.bind, Api.Expr.get, Api.Expr.getLit,
              v0, v1, v2, v3, v4, v5, v6, Services.pack3,
              Services.pack4, Services.pair, Services.fork,
              Services.leaf, Services.nil, Services.quote,
              Services.event, Services.negativeInt, Services.tagTerm,
              Body.runningCode, runningCode, runningCodeRaw, Body.tag,
              Body.bindI32, runningOutcome, tagCode, ApiCode.state,
              transitionCode] at direct
            exact direct
          let transitionFields := transitionCode_fields equal
          let beforeEq := transitionFields.1
          let eventEq := transitionFields.2.1
          let afterEq := transitionFields.2.2
          let runningFields := runningCode_fields beforeEq
          let controlEq := runningFields.1
          let envEq := runningFields.2.1
          let stateCodeEq := runningFields.2.2
          have controlRaw : rngOpenControlRaw (stringCode name) continuation =
              rngOpenControlRaw nameData contData :=
            by simpa [rngOpenControl] using controlEq
          let controlFields := rngOpenControlRaw_fields controlRaw
          let nameEq := controlFields.1
          let contEq := controlFields.2
          have magnitudeEq := openFailureEvent_magnitude negative eventEq
          have serviceProgram : Api.Holds program serviceStepSlot
              (Services.triple stateData (openFailureEventCode magnitude)
                stateNextData) := by
            have invoked := Api.Run.invoke.mp both.2
            simpa [stateData, stateNextData, magnitude,
              Api.bind, Api.Expr.get, Api.Expr.getLit,
              v0, v1, v2, Services.pack3, Services.pair, Services.fork,
              Services.leaf, Services.nil, Services.quote,
              Services.event, Services.negativeInt, Services.tagTerm,
              Body.bindI32, taggedCode, tagCode,
              ApiCode.state, openFailureEventCode, negativeIntCode,
              Services.triple] using invoked
          have service := serviceStep_lower serviceProgram
          rw [<- stateCodeEq, <- eventEq] at service
          have serviceResult := rngOpenFailureService_inverse state handle
            stateNextData negative service
          let closed := serviceResult.1
          let nextEq := serviceResult.2
          have canonicalAfter :
              runningCodeRaw contData
                  (bindI32 nameData (negativeIntCode magnitude) envData)
                  stateNextData =
                runningCode continuation
                  (bindI32 (stringCode name) (ApiCode.int32 handle) env)
                  state := by
            rw [nextEq]
            simp [runningCode, runningCodeRaw, bindI32,
              negativeIntCode, contEq, nameEq, envEq, magnitudeEq,
              int32_negative negative]
          have afterCanonical : after = runningCode continuation
              (bindI32 (stringCode name) (ApiCode.int32 handle) env) state := by
            rw [afterEq, canonicalAfter]
          exact Exists.intro state
            (And.intro afterCanonical
              (ApiStep.openFailure state handle negative closed))

theorem localNull_adequate (name : String) (next env : Data)
    (state : ApiState) (marker after : Data) :
    Api.Holds program controlSlot (transitionCode
      (runningCode (localNullControl name next) env state) marker after) <->
      marker = noEvent /\ after =
        runningCode next (bindPtrNull (stringCode name) .leaf env) state :=
  Iff.intro (localNull_inverse name next env state marker after) (by
    intro result
    rw [result.1, result.2]
    exact localNull_forward name next env state)

theorem rngOpen_success_adequate (name : String) (continuation env : Data)
    (state : ApiState) (handle : Int32) (next : ApiState)
    (positive : handle >= 0) :
    Api.Holds program controlSlot (transitionCode
      (runningCode (rngOpenControl name continuation) env state)
      (eventCode (.rngOpen handle (some handle)))
      (runningCode continuation
        (bindI32 (stringCode name) (ApiCode.int32 handle) env) next)) <->
      ApiStep state (.rngOpen handle (some handle)) next := by
  constructor
  . intro run
    have result := rngOpenSuccess_inverse name continuation env state handle _
      positive run
    cases result with
    | intro found result =>
    have fields := runningCode_fields (by simpa [runningCode] using result.1)
    have nextEq := ApiCode.state_injective fields.2.2
    subst nextEq
    exact result.2
  . intro apiStep
    cases apiStep with
    | openSuccess _ positive' closed =>
        exact control_forward
          (ControlStep.rngOpenSuccess name continuation env state handle
            positive closed)

theorem rngOpen_failure_adequate (name : String) (continuation env : Data)
    (state : ApiState) (handle : Int32) (next : ApiState)
    (negative : Not (handle >= 0)) :
    Api.Holds program controlSlot (transitionCode
      (runningCode (rngOpenControl name continuation) env state)
      (eventCode (.rngOpen handle none))
      (runningCode continuation
        (bindI32 (stringCode name) (ApiCode.int32 handle) env) next)) <->
      ApiStep state (.rngOpen handle none) next := by
  constructor
  . intro run
    have result := rngOpenFailure_inverse name continuation env state handle _
      negative run
    cases result with
    | intro found result =>
    have fields := runningCode_fields (by simpa [runningCode] using result.1)
    have nextEq := ApiCode.state_injective fields.2.2
    subst nextEq
    exact result.2
  . intro apiStep
    cases apiStep with
    | openFailure _ negative' closed =>
        exact control_forward
          (ControlStep.rngOpenFailure name continuation env state handle
            negative closed)

theorem eventCode_ne_noEvent (event : Event) :
    Not (eventCode event = noEvent) := by
  cases event <;> simp [eventCode, ApiCode.event, noEvent]

theorem allocEvent_not_openSuccess (cell : Option Ptr) (magnitude : Data) :
    Not (eventCode (.alloc cell) = openSuccessEventCode magnitude) := by
  intro equal
  simp [eventCode, ApiCode.event, openSuccessEventCode,
    nonnegativeIntCode] at equal

theorem allocEvent_not_openFailure (cell : Option Ptr) (magnitude : Data) :
    Not (eventCode (.alloc cell) = openFailureEventCode magnitude) := by
  intro equal
  simp [eventCode, ApiCode.event, openFailureEventCode,
    negativeIntCode] at equal

private theorem rngOpen_event_shape (name : String) (continuation env : Data)
    (state : ApiState) (marker after : Data)
    (run : Api.Holds program controlSlot (transitionCode
      (runningCode (rngOpenControl name continuation) env state)
      marker after)) :
    (exists magnitude : Data, marker = openSuccessEventCode magnitude) \/
      (exists magnitude : Data, marker = openFailureEventCode magnitude) := by
  change Api.Run program
    (Api.single (transitionCode
      (runningCode (rngOpenControl name continuation) env state) marker after))
    (program.body controlSlot) at run
  rw [program_control] at run
  rw [Api.Run.choice] at run
  cases run with
  | inl localRun =>
      simp only [localNullBody, exists4, Api.Run.existsValue] at localRun
      let nameData := localRun.choose
      let afterName := localRun.choose_spec
      let nextData := afterName.choose
      let afterNext := afterName.choose_spec
      let envData := afterNext.choose
      let afterEnv := afterNext.choose_spec
      let stateData := afterEnv.choose
      let localTest := afterEnv.choose_spec
      have direct := Api.Run.test.mp localTest
      have equal : transitionCode
          (runningCode (rngOpenControl name continuation) env state)
          marker after =
          transitionCode
            (runningCodeRaw (localNullControlRaw nameData nextData)
              envData stateData)
            noEvent
            (runningCodeRaw nextData
              (bindPtrNull nameData .leaf envData) stateData) := by
        simp only [Api.bind, Api.Expr.get, Api.Expr.getLit,
          v0, v1, v2, v3, v4, Services.pack3, Services.pack4,
          Services.pair, Services.fork, Services.leaf,
          Services.quote, Body.runningCode, runningCode, runningCodeRaw,
          Body.localNullControl, Body.tag, Services.tagTerm,
          runningOutcome, tagCode, ApiCode.state, transitionCode] at direct
        exact direct
      have beforeEq := (transitionCode_fields equal).1
      have controlEq := (runningCode_fields beforeEq).1
      have reversed : localNullControlRaw nameData nextData =
          rngOpenControlRaw (stringCode name) continuation :=
        by simpa [rngOpenControl] using controlEq.symm
      exact False.elim (localNullRaw_not_rngOpenRaw reversed)
  | inr rng =>
      dsimp [rngOpenBody] at rng
      rw [Api.Run.choice] at rng
      cases rng with
      | inl success =>
          simp only [exists6, Api.Run.existsValue] at success
          let nameData := success.choose
          let afterName := success.choose_spec
          let contData := afterName.choose
          let afterCont := afterName.choose_spec
          let envData := afterCont.choose
          let afterEnv := afterCont.choose_spec
          let stateData := afterEnv.choose
          let afterState := afterEnv.choose_spec
          let stateNextData := afterState.choose
          let afterStateNext := afterState.choose_spec
          let magnitude := afterStateNext.choose
          let both := afterStateNext.choose_spec
          rw [Api.Run.pair] at both
          have direct := Api.Run.test.mp both.1
          have equal : transitionCode
              (runningCode (rngOpenControl name continuation) env state)
              marker after =
              transitionCode
                (runningCodeRaw (rngOpenControlRaw nameData contData)
                  envData stateData)
                (openSuccessEventCode magnitude)
                (runningCodeRaw contData
                  (bindI32 nameData (nonnegativeIntCode magnitude) envData)
                  stateNextData) := by
            simp only [Api.bind, Api.Expr.get, Api.Expr.getLit,
              v0, v1, v2, v3, v4, v5, v6, Services.pack3,
              Services.pack4, Services.pair, Services.fork,
              Services.leaf, Services.some, Services.quote,
              Services.event, Services.nonnegativeInt, Services.tagTerm,
              Body.runningCode, runningCode, runningCodeRaw, Body.tag,
              Body.bindI32, runningOutcome, tagCode, ApiCode.state,
              transitionCode] at direct
            exact direct
          have shape : exists witness : Data,
              marker = openSuccessEventCode witness :=
            Exists.intro magnitude (transitionCode_fields equal).2.1
          exact Or.inl shape
      | inr failure =>
          simp only [exists6, Api.Run.existsValue] at failure
          let nameData := failure.choose
          let afterName := failure.choose_spec
          let contData := afterName.choose
          let afterCont := afterName.choose_spec
          let envData := afterCont.choose
          let afterEnv := afterCont.choose_spec
          let stateData := afterEnv.choose
          let afterState := afterEnv.choose_spec
          let stateNextData := afterState.choose
          let afterStateNext := afterState.choose_spec
          let magnitude := afterStateNext.choose
          let both := afterStateNext.choose_spec
          rw [Api.Run.pair] at both
          have direct := Api.Run.test.mp both.1
          have equal : transitionCode
              (runningCode (rngOpenControl name continuation) env state)
              marker after =
              transitionCode
                (runningCodeRaw (rngOpenControlRaw nameData contData)
                  envData stateData)
                (openFailureEventCode magnitude)
                (runningCodeRaw contData
                  (bindI32 nameData (negativeIntCode magnitude) envData)
                  stateNextData) := by
            simp only [Api.bind, Api.Expr.get, Api.Expr.getLit,
              v0, v1, v2, v3, v4, v5, v6, Services.pack3,
              Services.pack4, Services.pair, Services.fork,
              Services.leaf, Services.nil, Services.quote,
              Services.event, Services.negativeInt, Services.tagTerm,
              Body.runningCode, runningCode, runningCodeRaw, Body.tag,
              Body.bindI32, runningOutcome, tagCode, ApiCode.state,
              transitionCode] at direct
            exact direct
          have shape : exists witness : Data,
              marker = openFailureEventCode witness :=
            Exists.intro magnitude (transitionCode_fields equal).2.1
          exact Or.inr shape

theorem rngOpen_rejects_alloc (name : String) (continuation env : Data)
    (state : ApiState) (cell : Option Ptr) (after : Data) :
    Not (Api.Holds program controlSlot (transitionCode
      (runningCode (rngOpenControl name continuation) env state)
      (eventCode (.alloc cell)) after)) := by
  intro run
  rcases rngOpen_event_shape name continuation env state
    (eventCode (.alloc cell)) after run with success | failure
  . cases success with
    | intro magnitude markerEq =>
    exact allocEvent_not_openSuccess cell magnitude markerEq
  . cases failure with
    | intro magnitude markerEq =>
    exact allocEvent_not_openFailure cell magnitude markerEq

theorem localNull_no_external_event (name : String) (next env : Data)
    (state : ApiState) (event : Event) (after : Data) :
    Not (Api.Holds program controlSlot (transitionCode
      (runningCode (localNullControl name next) env state)
      (eventCode event) after)) := by
  intro run
  have result := (localNull_adequate name next env state
    (eventCode event) after).mp run
  exact eventCode_ne_noEvent event result.1

theorem localNull_preserves_state (name : String) (next env : Data)
    (state : ApiState) (marker after : Data)
    (run : Api.Holds program controlSlot (transitionCode
      (runningCode (localNullControl name next) env state) marker after)) :
    after = runningCode next
      (bindPtrNull (stringCode name) .leaf env) state :=
  (localNull_adequate name next env state marker after).mp run |>.2

end Gnosis.Language.ProgramLogic
