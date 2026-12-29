import Language.ProgramLogic

/-! Focused checks for the first SL program-control fragment. -/

namespace Gnosis.Language.Tests.ProgramLogic

open Gnosis.Libraries
open Gnosis.Libraries.Object
open Gnosis.Libraries.Services
open Gnosis.Language
open Gnosis.Language.ProgramLogic

private def continuation : Data :=
  rngOpenControl "rng" .leaf

private def afterLocal : Data :=
  runningCode continuation
    (bindPtrNull (stringCode "head") .leaf .leaf) ApiState.initial

private def afterOpen : Data :=
  runningCode .leaf
    (bindI32 (stringCode "rng") (ApiCode.int32 17)
      (bindPtrNull (stringCode "head") .leaf .leaf))
    { ApiState.initial with openRng := some 17 }

example : Api.Holds ProgramLogic.program controlSlot (transitionCode
    (runningCode
      (localNullControl "head" continuation) .leaf ApiState.initial)
    noEvent afterLocal) :=
  localNull_forward "head" continuation .leaf ApiState.initial

example : Api.Holds ProgramLogic.program controlSlot (transitionCode
    afterLocal (eventCode (.rngOpen 17 (some 17))) afterOpen) :=
  (rngOpen_success_adequate "rng" .leaf
    (bindPtrNull (stringCode "head") .leaf .leaf) ApiState.initial 17
    { ApiState.initial with openRng := some 17 } (by decide)).mpr
      (.openSuccess ApiState.initial 17 (by decide) rfl)

example :
    let failed := runningCode .leaf
      (bindI32 (stringCode "rng") (ApiCode.int32 (-1))
        (bindPtrNull (stringCode "head") .leaf .leaf)) ApiState.initial
    Api.Holds ProgramLogic.program controlSlot (transitionCode
      afterLocal (eventCode (.rngOpen (-1) none)) failed) :=
  (rngOpen_failure_adequate "rng" .leaf
    (bindPtrNull (stringCode "head") .leaf .leaf) ApiState.initial (-1)
    ApiState.initial (by decide)).mpr
      (.openFailure ApiState.initial (-1) (by decide) rfl)

example : Not (Api.Holds ProgramLogic.program controlSlot (transitionCode
    afterLocal (eventCode (.alloc (some { id := 1 }))) afterOpen)) :=
  rngOpen_rejects_alloc "rng" .leaf
    (bindPtrNull (stringCode "head") .leaf .leaf) ApiState.initial
    (some { id := 1 }) afterOpen

example : Not (Api.Holds ProgramLogic.program controlSlot (transitionCode
    (runningCode (localNullControl "head" continuation) .leaf ApiState.initial)
    (eventCode (.alloc none)) afterLocal)) :=
  localNull_no_external_event "head" continuation .leaf ApiState.initial
    (.alloc none) afterLocal

end Gnosis.Language.Tests.ProgramLogic
