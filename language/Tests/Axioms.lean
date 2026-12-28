import Lean.Elab.Command
import Language.ApiLogic
import Language.ApiResources
import Language.ApiReplay
import Language.ApiDerivability
import Language.ApiAdequacy
import Language.Interpreter

#print axioms Gnosis.Language.runWithFuel_apiTrace
#print axioms Gnosis.Language.runWithFuel_stateAgrees
#print axioms Gnosis.Language.runWithFuel_allocatorSound
#print axioms Gnosis.Language.ApiState.initial_allocatorSound
#print axioms Gnosis.Language.ApiStep.preservesAllocatorSound
#print axioms Gnosis.Language.ApiTrace.preservesAllocatorSound
#print axioms Gnosis.Language.ApiState.next_identity_fresh
#print axioms Gnosis.Language.ApiLogic.equationsAccepted
#print axioms Gnosis.Language.ApiDerivability.allocFailureDerivation
#print axioms Gnosis.Language.ApiDerivability.allocSuccessDerivation
#print axioms Gnosis.Language.ApiDerivability.allocSuccessTransitionDerivation
#print axioms Gnosis.Language.ApiDerivability.drawStepDerivation
#print axioms Gnosis.Language.ApiAdequacy.allocationStep_of_derivation

open Lean in
#eval show Lean.CoreM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Gnosis.Language.runWithFuel_apiTrace,
      ``Gnosis.Language.runWithFuel_stateAgrees,
      ``Gnosis.Language.runWithFuel_allocatorSound,
      ``Gnosis.Language.ApiState.initial_allocatorSound,
      ``Gnosis.Language.ApiStep.preservesAllocatorSound,
      ``Gnosis.Language.ApiTrace.preservesAllocatorSound,
      ``Gnosis.Language.ApiState.next_identity_fresh,
      ``Gnosis.Language.ApiLogic.equationsAccepted,
      ``Gnosis.Language.ApiDerivability.allocFailureDerivation,
      ``Gnosis.Language.ApiDerivability.allocSuccessDerivation,
      ``Gnosis.Language.ApiDerivability.allocSuccessTransitionDerivation,
      ``Gnosis.Language.ApiDerivability.drawStepDerivation,
      ``Gnosis.Language.ApiAdequacy.allocationStep_of_derivation] do
    let dependencies <- Lean.collectAxioms name
    for dependency in dependencies.toList do
      unless allowed.contains dependency do
        throwError "unexpected axiom {dependency} in {name}"
  logInfo "Checked interpreter trace proof axiom bounds."

#print axioms Gnosis.Language.ApiCorrespondence.family_iff
#print axioms Gnosis.Language.ApiCorrespondence.allocation_iff
#print axioms Gnosis.Language.ApiCorrespondence.draw_iff
#print axioms Gnosis.Language.ApiCorrespondence.writeAppend
#print axioms Gnosis.Language.ApiCorrespondence.write_iff
#print axioms Gnosis.Language.ApiCorrespondence.initial
#print axioms Gnosis.Language.ApiCorrespondence.lookup
#print axioms Gnosis.Language.ApiCorrespondence.Change.exactResult
#print axioms Gnosis.Language.ApiCorrespondence.Change.keys
#print axioms Gnosis.Language.ApiCorrespondence.preserves
#print axioms Gnosis.Language.ApiCorrespondence.lookupExact
#print axioms Gnosis.Language.ApiCorrespondence.select_iff
#print axioms Gnosis.Language.ApiCorrespondence.recoverStep
#print axioms Gnosis.Language.ApiCorrespondence.step_iff
#print axioms Gnosis.Language.ApiCorrespondence.trace_iff
#print axioms Gnosis.Language.ApiCorrespondence.runWithFuel_SL
#print axioms Gnosis.Language.ApiResources.join
#print axioms Gnosis.Language.ApiResources.preserved
#print axioms Gnosis.Language.ApiResources.permitted_iff
#print axioms Gnosis.Language.ApiResources.frameTrace
#print axioms Gnosis.Language.ApiResources.runWithFuel_framed
#print axioms Gnosis.Language.ApiCorrespondence.allocationRaw
#print axioms Gnosis.Language.ApiCorrespondence.drawRaw
#print axioms Gnosis.Language.ApiCorrespondence.writeRaw
#print axioms Gnosis.Language.ApiCorrespondence.answer_iff
#print axioms Gnosis.Language.ApiStep.checked
#print axioms Gnosis.Language.ApiTrace.checked
#print axioms Gnosis.Language.ApiTrace.replay
#print axioms Gnosis.Language.replayAgreement
#print axioms Gnosis.Language.replay_iff
#print axioms Gnosis.Language.traceUnique
#print axioms Gnosis.Language.runHasValidApiTrace_iff
#print axioms Gnosis.Language.runWithFuel_replays

open Lean in
#eval show Lean.CoreM Unit from do
  let check := fun (allowed : List Name) (names : List Name) => do
    for name in names do
      let deps <- Lean.collectAxioms name
      for dep in deps.toList do
        unless allowed.contains dep do
          throwError "unexpected axiom {dep} in {name}"
  check [``propext, ``Classical.choice, ``Quot.sound]
    [``Gnosis.Language.ApiCorrespondence.family_iff,
     ``Gnosis.Language.ApiCorrespondence.allocation_iff,
     ``Gnosis.Language.ApiCorrespondence.draw_iff,
     ``Gnosis.Language.ApiCorrespondence.writeAppend,
     ``Gnosis.Language.ApiCorrespondence.write_iff,
     ``Gnosis.Language.ApiCorrespondence.Change.exactResult,
     ``Gnosis.Language.ApiCorrespondence.Change.keys,
     ``Gnosis.Language.ApiCorrespondence.preserves,
     ``Gnosis.Language.ApiCorrespondence.lookupExact,
     ``Gnosis.Language.ApiCorrespondence.recoverStep,
     ``Gnosis.Language.ApiCorrespondence.step_iff,
     ``Gnosis.Language.ApiCorrespondence.trace_iff,
     ``Gnosis.Language.ApiCorrespondence.runWithFuel_SL,
     ``Gnosis.Language.ApiResources.join,
     ``Gnosis.Language.ApiResources.preserved,
     ``Gnosis.Language.ApiResources.permitted_iff,
     ``Gnosis.Language.ApiResources.frameTrace,
     ``Gnosis.Language.ApiResources.runWithFuel_framed,
     ``Gnosis.Language.ApiCorrespondence.allocationRaw,
     ``Gnosis.Language.ApiCorrespondence.drawRaw,
     ``Gnosis.Language.ApiCorrespondence.writeRaw,
     ``Gnosis.Language.ApiCorrespondence.answer_iff,
     ``Gnosis.Language.ApiStep.checked,
     ``Gnosis.Language.ApiTrace.checked,
     ``Gnosis.Language.ApiTrace.replay,
     ``Gnosis.Language.replay_iff,
     ``Gnosis.Language.traceUnique,
     ``Gnosis.Language.runHasValidApiTrace_iff,
     ``Gnosis.Language.runWithFuel_replays]
  check [``propext, ``Quot.sound]
    [``Gnosis.Language.ApiCorrespondence.initial,
     ``Gnosis.Language.ApiCorrespondence.lookup,
     ``Gnosis.Language.ApiCorrespondence.select_iff]
  check [``propext, ``Classical.choice]
    [``Gnosis.Language.replayAgreement]
  logInfo "Checked SL trace, replay and frame axiom bounds."
