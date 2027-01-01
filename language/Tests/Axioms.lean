import Language.Effects
import Lean.Elab.Command
import Language.ApiLogic
import Language.ApiResources
import Language.ApiReplay
import Language.ApiDerivability
import Language.ApiAdequacy
import Language.Interpreter
import Language.ProgramLogic
import Language.MemoryNodes
import Language.MemoryAllocator
import Language.MemoryIO
import Language.ProgramValues
import Language.ProgramLinear
import Language.ProgramCalls

#print axioms Gnosis.Language.Memory.service_separate
#print axioms Gnosis.Language.Memory.transition_iff
#print axioms Gnosis.Language.Memory.path_iff
#print axioms Gnosis.Language.Memory.Source.trace
#print axioms Gnosis.Language.Memory.Source.cleanup
#print axioms Gnosis.Language.Memory.Source.execution
#print axioms Gnosis.Language.Memory.Source.agreement
#print axioms Gnosis.Language.Effects.arguments
#print axioms Gnosis.Language.Effects.unique
#print axioms Gnosis.Language.Effects.Returns.trace
#print axioms Gnosis.Language.Effects.Returns.eventually
#print axioms Gnosis.Language.Effects.run
#print axioms Gnosis.Language.Memory.Source.Checked.agreement
#print axioms Gnosis.Language.Memory.Source.check
#print axioms Gnosis.Language.Memory.unique_streams
#print axioms Gnosis.Language.Memory.send_iff
#print axioms Gnosis.Language.Memory.Send.frame
#print axioms Gnosis.Language.Memory.Send.context
#print axioms Gnosis.Language.Memory.unreadable
#print axioms Gnosis.Language.Memory.Send.error
#print axioms Gnosis.Language.Memory.Send.remaining
#print axioms Gnosis.Language.Memory.send_store
#print axioms Gnosis.Language.Memory.Layout.store_load
#print axioms Gnosis.Language.Memory.Layout.store_iff
#print axioms Gnosis.Language.Memory.Layout.injective
#print axioms Gnosis.Language.Memory.little_length
#print axioms Gnosis.Language.Memory.little_roundTrip
#print axioms Gnosis.Language.Memory.inputRoundTrip
#print axioms Gnosis.Language.Memory.fromValue_exact
#print axioms Gnosis.Language.Memory.pairIndex_injective
#print axioms Gnosis.Language.Memory.region_append
#print axioms Gnosis.Language.Memory.unique_region
#print axioms Gnosis.Language.Memory.unique_context
#print axioms Gnosis.Language.Memory.focus
#print axioms Gnosis.Language.Memory.range_write
#print axioms Gnosis.Language.Memory.write_context
#print axioms Gnosis.Language.Memory.free_context
#print axioms Gnosis.Language.Memory.issue_context
#print axioms Gnosis.Language.Memory.malloc_context
#print axioms Gnosis.Language.Memory.calloc_context
#print axioms Gnosis.Language.Memory.realloc_context
#print axioms Gnosis.Language.Memory.read_context
#print axioms Gnosis.Language.Memory.write_adequate
#print axioms Gnosis.Language.Memory.write_bound
#print axioms Gnosis.Language.Memory.typed_write
#print axioms Gnosis.Language.Memory.image_size
#print axioms Gnosis.Language.Memory.valuePatch
#print axioms Gnosis.Language.Memory.linkPatch
#print axioms Gnosis.Language.Memory.readyFields
#print axioms Gnosis.Language.Memory.initializeNode
#print axioms Gnosis.Language.Memory.initial
#print axioms Gnosis.Language.Memory.extend
#print axioms Gnosis.Language.Memory.materialize_exact
#print axioms Gnosis.Language.Memory.chainBytes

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
#print axioms Gnosis.Language.ProgramLogic.localNull_adequate
#print axioms Gnosis.Language.ProgramLogic.rngOpen_success_adequate
#print axioms Gnosis.Language.ProgramLogic.rngOpen_failure_adequate
#print axioms Gnosis.Language.ProgramLogic.rngOpen_rejects_alloc
#print axioms Gnosis.Language.ProgramLogic.localNull_no_external_event
#print axioms Gnosis.Language.ProgramLogic.localNull_preserves_state
#print axioms Gnosis.Language.ProgramMachine.initial_forward
#print axioms Gnosis.Language.ProgramMachine.sequence_forward
#print axioms Gnosis.Language.ProgramMachine.bind_variable_forward
#print axioms Gnosis.Language.ProgramMachine.bind_null_forward
#print axioms Gnosis.Language.ProgramMachine.local_null_forward
#print axioms Gnosis.Language.ProgramMachine.assign_variable_forward
#print axioms Gnosis.Language.ProgramMachine.bind_alloc_failure_forward
#print axioms Gnosis.Language.ProgramMachine.bind_alloc_success_forward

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

#print axioms Gnosis.Language.ProgramMachine.lookup_iff
#print axioms Gnosis.Language.ProgramMachine.update_iff
#print axioms Gnosis.Language.ProgramMachine.namedLookup
#print axioms Gnosis.Language.ProgramMachine.namedUpdate
#print axioms Gnosis.Language.ProgramMachine.initial_iff
#print axioms Gnosis.Language.ProgramMachine.service_iff
#print axioms Gnosis.Language.ProgramMachine.projects
#print axioms Gnosis.Language.ProgramMachine.tagEq
#print axioms Gnosis.Language.ProgramMachine.numEq
#print axioms Gnosis.Language.ProgramMachine.evalVar
#print axioms Gnosis.Language.ProgramMachine.evalLtZero
#print axioms Gnosis.Language.ProgramMachine.evalBoolNot
#print axioms Gnosis.Language.ProgramMachine.evalU32Zero
#print axioms Gnosis.Language.ProgramMachine.evalI32
#print axioms Gnosis.Language.ProgramMachine.evalI64
#print axioms Gnosis.Language.ProgramMachine.evalNull
#print axioms Gnosis.Language.ProgramMachine.evalPtrNull
#print axioms Gnosis.Language.ProgramMachine.evalDrawOk
#print axioms Gnosis.Language.ProgramMachine.evalDrawValue
#print axioms Gnosis.Language.ProgramMachine.evalNoOpen
#print axioms Gnosis.Language.ProgramMachine.evalNoAlloc
#print axioms Gnosis.Language.ProgramMachine.evalDecr
#print axioms Gnosis.Language.ProgramMachine.serviceNotPure
#print axioms Gnosis.Language.ProgramMachine.request_rngDraw
#print axioms Gnosis.Language.ProgramMachine.request_rngClose
#print axioms Gnosis.Language.ProgramMachine.request_loadValue
#print axioms Gnosis.Language.ProgramMachine.request_loadNext
#print axioms Gnosis.Language.ProgramMachine.request_stdoutWrite
#print axioms Gnosis.Language.ProgramMachine.request_storeValue
#print axioms Gnosis.Language.ProgramMachine.request_storeNext
#print axioms Gnosis.Language.ProgramMachine.request_releaseNode
#print axioms Gnosis.Language.ProgramMachine.request_rngOpen
#print axioms Gnosis.Language.ProgramMachine.request_allocNode
#print axioms Gnosis.Language.ProgramMachine.noVariableRequest
#print axioms Gnosis.Language.ProgramMachine.request_iff
#print axioms Gnosis.Language.ProgramMachine.local_iff
#print axioms Gnosis.Language.ProgramMachine.ite_iff
#print axioms Gnosis.Language.ProgramMachine.seq_iff
#print axioms Gnosis.Language.ProgramMachine.while_iff
#print axioms Gnosis.Language.ProgramMachine.return_iff
#print axioms Gnosis.Language.ProgramMachine.assign_iff
#print axioms Gnosis.Language.ProgramMachine.effect_iff
#print axioms Gnosis.Language.ProgramMachine.bind_iff
#print axioms Gnosis.Language.ProgramMachine.unit_iff
#print axioms Gnosis.Language.ProgramMachine.leaveScope_iff
#print axioms Gnosis.Language.ProgramMachine.finishWhile_iff
#print axioms Gnosis.Language.ProgramMachine.finishSequence_iff
#print axioms Gnosis.Language.ProgramMachine.external_iff
#print axioms Gnosis.Language.ProgramMachine.bindEvent
#print axioms Gnosis.Language.ProgramMachine.effectEvent
#print axioms Gnosis.Language.ProgramMachine.open_rejects_alloc
#print axioms Gnosis.Language.ProgramMachine.bindSilent
#print axioms Gnosis.Language.ProgramMachine.effectSilent
#print axioms Gnosis.Language.ProgramMachine.bind_rng_open_success_forward
#print axioms Gnosis.Language.ProgramMachine.bind_rng_open_failure_forward
#print axioms Gnosis.Language.ProgramMachine.noSilentService
#print axioms Gnosis.Language.ProgramMachine.drawHandle
#print axioms Gnosis.Language.ProgramMachine.preservesMachine
#print axioms Gnosis.Language.ProgramMachine.one_iff
#print axioms Gnosis.Language.ProgramMachine.run_unfold
#print axioms Gnosis.Language.ProgramMachine.run_iff
#print axioms Gnosis.Language.ProgramMachine.Execution.append
#print axioms Gnosis.Language.ProgramMachine.Step.silent
#print axioms Gnosis.Language.ProgramMachine.Execution.apiTrace
#print axioms Gnosis.Language.ProgramMachine.traceOfRun
#print axioms Gnosis.Language.ProgramMachine.frameOfRun
#print axioms Gnosis.Language.ApiCode.int64_injective
#print axioms Gnosis.Language.ProgramLogic.name_injective
#print axioms Gnosis.Language.ProgramLogic.value_injective
#print axioms Gnosis.Language.ProgramLogic.env_injective
#print axioms Gnosis.Language.Memory.Chain.allocated
#print axioms Gnosis.Language.Memory.Chain.stored
#print axioms Gnosis.Language.Memory.Chain.linked
#print axioms Gnosis.Language.Memory.Chain.resultWalk
#print axioms Gnosis.Language.ProgramMachine.Linear.cellsPerm
#print axioms Gnosis.Language.ProgramMachine.Linear.uniquePerm
#print axioms Gnosis.Language.ProgramMachine.Linear.uniqueCells
#print axioms Gnosis.Language.ProgramMachine.Linear.uniqueServices
#print axioms Gnosis.Language.ProgramMachine.Linear.unique
#print axioms Gnosis.Language.ProgramMachine.Linear.Replace.exactChange
#print axioms Gnosis.Language.ProgramMachine.Linear.Replace.idle
#print axioms Gnosis.Language.ProgramMachine.Linear.Replace.exchange
#print axioms Gnosis.Language.ProgramMachine.Linear.Replace.right
#print axioms Gnosis.Language.ProgramMachine.Linear.Replace.left
#print axioms Gnosis.Language.ProgramMachine.Linear.Replace.combine
#print axioms Gnosis.Language.ProgramMachine.Linear.collect
#print axioms Gnosis.Language.ProgramMachine.Linear.Replace.sequents
#print axioms Gnosis.Language.ProgramMachine.Linear.assignment
#print axioms Gnosis.Language.ProgramMachine.Linear.localChange
#print axioms Gnosis.Language.ProgramMachine.Linear.serviceChange
#print axioms Gnosis.Language.ProgramMachine.Linear.AtState.unique
#print axioms Gnosis.Language.ProgramMachine.Linear.Fires.exchange
#print axioms Gnosis.Language.ProgramMachine.Linear.fire
#print axioms Gnosis.Language.ProgramMachine.Linear.Fires.step
#print axioms Gnosis.Language.ProgramMachine.Linear.transition_iff
#print axioms Gnosis.Language.ProgramMachine.Linear.Transition.erase
#print axioms Gnosis.Language.ProgramMachine.Linear.Run.erase
#print axioms Gnosis.Language.ProgramMachine.Linear.liftRun
#print axioms Gnosis.Language.ProgramMachine.Linear.linear_iff
#print axioms Gnosis.Language.ProgramMachine.Linear.AtState.exchange
#print axioms Gnosis.Language.ProgramMachine.Linear.Transition.exchange
#print axioms Gnosis.Language.ProgramMachine.Linear.Run.exchange
#print axioms Gnosis.Language.ProgramMachine.Linear.Run.endpoints
#print axioms Gnosis.Language.ProgramMachine.Linear.noAliasClaim
#print axioms Gnosis.Language.ProgramMachine.Linear.payload
#print axioms Gnosis.Language.ProgramMachine.Linear.cell_injective
#print axioms Gnosis.Language.ProgramMachine.Linear.Walk.exchange
#print axioms Gnosis.Language.ProgramMachine.Linear.Walk.length
#print axioms Gnosis.Language.ProgramMachine.Linear.Walk.determined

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
  check [``propext, ``Classical.choice, ``Quot.sound]
    [``Gnosis.Language.ProgramLogic.localNull_adequate,
     ``Gnosis.Language.ProgramLogic.rngOpen_success_adequate,
     ``Gnosis.Language.ProgramLogic.rngOpen_failure_adequate,
     ``Gnosis.Language.ProgramLogic.rngOpen_rejects_alloc,
     ``Gnosis.Language.ProgramLogic.localNull_no_external_event,
     ``Gnosis.Language.ProgramLogic.localNull_preserves_state]
  check [``propext, ``Classical.choice, ``Quot.sound]
    [``Gnosis.Language.ProgramMachine.initial_forward,
     ``Gnosis.Language.ProgramMachine.sequence_forward,
     ``Gnosis.Language.ProgramMachine.bind_variable_forward,
     ``Gnosis.Language.ProgramMachine.bind_null_forward,
     ``Gnosis.Language.ProgramMachine.local_null_forward,
     ``Gnosis.Language.ProgramMachine.assign_variable_forward,
     ``Gnosis.Language.ProgramMachine.bind_alloc_failure_forward,
     ``Gnosis.Language.ProgramMachine.bind_alloc_success_forward]
  check [``propext, ``Classical.choice]
    [``Gnosis.Language.replayAgreement]
  check [``propext, ``Classical.choice, ``Quot.sound]
    [``Gnosis.Language.ProgramMachine.lookup_iff,
     ``Gnosis.Language.ProgramMachine.update_iff,
     ``Gnosis.Language.ProgramMachine.namedLookup,
     ``Gnosis.Language.ProgramMachine.namedUpdate,
     ``Gnosis.Language.ProgramMachine.initial_iff,
     ``Gnosis.Language.ProgramMachine.service_iff,
     ``Gnosis.Language.ProgramMachine.projects,
     ``Gnosis.Language.ProgramMachine.evalVar,
     ``Gnosis.Language.ProgramMachine.evalLtZero,
     ``Gnosis.Language.ProgramMachine.evalBoolNot,
     ``Gnosis.Language.ProgramMachine.evalU32Zero,
     ``Gnosis.Language.ProgramMachine.evalI32,
     ``Gnosis.Language.ProgramMachine.evalI64,
     ``Gnosis.Language.ProgramMachine.evalNull,
     ``Gnosis.Language.ProgramMachine.evalPtrNull,
     ``Gnosis.Language.ProgramMachine.evalDrawOk,
     ``Gnosis.Language.ProgramMachine.evalDrawValue,
     ``Gnosis.Language.ProgramMachine.evalNoOpen,
     ``Gnosis.Language.ProgramMachine.evalNoAlloc,
     ``Gnosis.Language.ProgramMachine.evalDecr,
     ``Gnosis.Language.ProgramMachine.serviceNotPure,
     ``Gnosis.Language.ProgramMachine.request_rngDraw,
     ``Gnosis.Language.ProgramMachine.request_rngClose,
     ``Gnosis.Language.ProgramMachine.request_loadValue,
     ``Gnosis.Language.ProgramMachine.request_loadNext,
     ``Gnosis.Language.ProgramMachine.request_stdoutWrite,
     ``Gnosis.Language.ProgramMachine.request_storeValue,
     ``Gnosis.Language.ProgramMachine.request_storeNext,
     ``Gnosis.Language.ProgramMachine.request_releaseNode,
     ``Gnosis.Language.ProgramMachine.request_rngOpen,
     ``Gnosis.Language.ProgramMachine.request_allocNode,
     ``Gnosis.Language.ProgramMachine.noVariableRequest,
     ``Gnosis.Language.ProgramMachine.request_iff,
     ``Gnosis.Language.ProgramMachine.local_iff,
     ``Gnosis.Language.ProgramMachine.ite_iff,
     ``Gnosis.Language.ProgramMachine.seq_iff,
     ``Gnosis.Language.ProgramMachine.while_iff,
     ``Gnosis.Language.ProgramMachine.return_iff,
     ``Gnosis.Language.ProgramMachine.assign_iff,
     ``Gnosis.Language.ProgramMachine.effect_iff,
     ``Gnosis.Language.ProgramMachine.bind_iff,
     ``Gnosis.Language.ProgramMachine.unit_iff,
     ``Gnosis.Language.ProgramMachine.leaveScope_iff,
     ``Gnosis.Language.ProgramMachine.finishWhile_iff,
     ``Gnosis.Language.ProgramMachine.finishSequence_iff,
     ``Gnosis.Language.ProgramMachine.external_iff,
     ``Gnosis.Language.ProgramMachine.bindEvent,
     ``Gnosis.Language.ProgramMachine.effectEvent,
     ``Gnosis.Language.ProgramMachine.open_rejects_alloc,
     ``Gnosis.Language.ProgramMachine.bindSilent,
     ``Gnosis.Language.ProgramMachine.effectSilent,
     ``Gnosis.Language.ProgramMachine.bind_rng_open_success_forward,
     ``Gnosis.Language.ProgramMachine.bind_rng_open_failure_forward,
     ``Gnosis.Language.ProgramMachine.noSilentService,
     ``Gnosis.Language.ProgramMachine.drawHandle,
     ``Gnosis.Language.ProgramMachine.preservesMachine,
     ``Gnosis.Language.ProgramMachine.one_iff,
     ``Gnosis.Language.ProgramMachine.run_unfold,
     ``Gnosis.Language.ProgramMachine.run_iff,
     ``Gnosis.Language.ProgramMachine.Execution.append,
     ``Gnosis.Language.ProgramMachine.Step.silent,
     ``Gnosis.Language.ProgramMachine.Execution.apiTrace,
     ``Gnosis.Language.ProgramMachine.traceOfRun,
     ``Gnosis.Language.ProgramMachine.frameOfRun,
     ``Gnosis.Language.ApiCode.int64_injective,
      ``Gnosis.Language.ProgramLogic.name_injective,
      ``Gnosis.Language.ProgramLogic.value_injective,
      ``Gnosis.Language.ProgramLogic.env_injective,
      ``Gnosis.Language.Memory.Chain.allocated,
     ``Gnosis.Language.Memory.Chain.stored,
     ``Gnosis.Language.Memory.Chain.linked,
     ``Gnosis.Language.Memory.Chain.resultWalk]
  check [``propext]
    [``Gnosis.Language.ProgramMachine.tagEq,
     ``Gnosis.Language.ProgramMachine.numEq]
  check [``propext, ``Quot.sound]
    [``Gnosis.Language.ProgramMachine.Linear.cellsPerm,
     ``Gnosis.Language.ProgramMachine.Linear.payload]
  check [``propext, ``Classical.choice, ``Quot.sound]
    [``Gnosis.Language.ProgramMachine.Linear.uniquePerm,
     ``Gnosis.Language.ProgramMachine.Linear.uniqueCells,
     ``Gnosis.Language.ProgramMachine.Linear.uniqueServices,
     ``Gnosis.Language.ProgramMachine.Linear.unique,
     ``Gnosis.Language.ProgramMachine.Linear.assignment,
     ``Gnosis.Language.ProgramMachine.Linear.localChange,
     ``Gnosis.Language.ProgramMachine.Linear.serviceChange,
     ``Gnosis.Language.ProgramMachine.Linear.AtState.unique,
     ``Gnosis.Language.ProgramMachine.Linear.Fires.exchange,
     ``Gnosis.Language.ProgramMachine.Linear.fire,
     ``Gnosis.Language.ProgramMachine.Linear.Fires.step,
     ``Gnosis.Language.ProgramMachine.Linear.transition_iff,
     ``Gnosis.Language.ProgramMachine.Linear.Transition.erase,
     ``Gnosis.Language.ProgramMachine.Linear.Run.erase,
     ``Gnosis.Language.ProgramMachine.Linear.liftRun,
     ``Gnosis.Language.ProgramMachine.Linear.linear_iff,
     ``Gnosis.Language.ProgramMachine.Linear.Transition.exchange,
     ``Gnosis.Language.ProgramMachine.Linear.Run.exchange,
     ``Gnosis.Language.ProgramMachine.Linear.Run.endpoints,
     ``Gnosis.Language.ProgramMachine.Linear.cell_injective,
     ``Gnosis.Language.ProgramMachine.Linear.Walk.determined]
  check [``propext]
    [``Gnosis.Language.ProgramMachine.Linear.Replace.exactChange,
     ``Gnosis.Language.ProgramMachine.Linear.Replace.right,
     ``Gnosis.Language.ProgramMachine.Linear.Replace.left,
     ``Gnosis.Language.ProgramMachine.Linear.Replace.combine,
     ``Gnosis.Language.ProgramMachine.Linear.Walk.exchange,
     ``Gnosis.Language.ProgramMachine.Linear.Walk.length]
  check []
    [``Gnosis.Language.ProgramMachine.Linear.Replace.idle,
     ``Gnosis.Language.ProgramMachine.Linear.Replace.exchange,
     ``Gnosis.Language.ProgramMachine.Linear.collect,
     ``Gnosis.Language.ProgramMachine.Linear.Replace.sequents]
  check [``propext, ``Classical.choice]
    [``Gnosis.Language.ProgramMachine.Linear.AtState.exchange,
     ``Gnosis.Language.ProgramMachine.Linear.noAliasClaim]
  check [``propext, ``Classical.choice, ``Quot.sound]
    [``Gnosis.Language.Memory.Layout.store_load,
     ``Gnosis.Language.Memory.Layout.store_iff,
     ``Gnosis.Language.Memory.little_roundTrip,
     ``Gnosis.Language.Memory.inputRoundTrip,
     ``Gnosis.Language.Memory.pairIndex_injective,
     ``Gnosis.Language.Memory.region_append,
     ``Gnosis.Language.Memory.unique_region,
     ``Gnosis.Language.Memory.unique_context,
     ``Gnosis.Language.Memory.focus,
     ``Gnosis.Language.Memory.range_write,
     ``Gnosis.Language.Memory.write_context,
     ``Gnosis.Language.Memory.free_context,
     ``Gnosis.Language.Memory.issue_context,
     ``Gnosis.Language.Memory.malloc_context,
     ``Gnosis.Language.Memory.calloc_context,
     ``Gnosis.Language.Memory.realloc_context,
     ``Gnosis.Language.Memory.read_context,
     ``Gnosis.Language.Memory.write_adequate,
     ``Gnosis.Language.Memory.write_bound,
     ``Gnosis.Language.Memory.typed_write,
     ``Gnosis.Language.Memory.valuePatch,
     ``Gnosis.Language.Memory.linkPatch,
     ``Gnosis.Language.Memory.initializeNode,
     ``Gnosis.Language.Memory.extend,
     ``Gnosis.Language.Memory.materialize_exact,
     ``Gnosis.Language.Memory.chainBytes]
  check []
    [``Gnosis.Language.Memory.Layout.injective,
     ``Gnosis.Language.Memory.readyFields]
  check [``propext]
    [``Gnosis.Language.Memory.little_length,
     ``Gnosis.Language.Memory.image_size]
  check [``propext, ``Classical.choice]
    [``Gnosis.Language.Memory.fromValue_exact,
     ``Gnosis.Language.Memory.initial]
  check [``propext, ``Classical.choice, ``Quot.sound]
    [``Gnosis.Language.Memory.service_separate,
     ``Gnosis.Language.Memory.transition_iff,
     ``Gnosis.Language.Memory.path_iff,
     ``Gnosis.Language.Memory.Source.trace,
     ``Gnosis.Language.Memory.Source.cleanup,
     ``Gnosis.Language.Memory.Source.execution,
     ``Gnosis.Language.Memory.Source.agreement,
     ``Gnosis.Language.Effects.arguments,
     ``Gnosis.Language.Effects.unique,
     ``Gnosis.Language.Effects.Returns.trace,
     ``Gnosis.Language.Effects.Returns.eventually,
     ``Gnosis.Language.Effects.run,
     ``Gnosis.Language.Memory.Source.Checked.agreement,
     ``Gnosis.Language.Memory.Source.check,
     ``Gnosis.Language.Memory.unique_streams,
     ``Gnosis.Language.Memory.send_iff,
     ``Gnosis.Language.Memory.Send.frame,
     ``Gnosis.Language.Memory.Send.context,
     ``Gnosis.Language.Memory.unreadable,
     ``Gnosis.Language.Memory.Send.error,
     ``Gnosis.Language.Memory.Send.remaining,
     ``Gnosis.Language.Memory.send_store]
  logInfo "Checked byte memory axiom bounds."
  logInfo "Checked SL trace, control, finite context, construction, replay and frame axiom bounds."
