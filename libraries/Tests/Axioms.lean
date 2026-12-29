import Lean.Elab.Command
import Libraries

#print axioms Gnosis.Libraries.Primitives.take_exact
#print axioms Gnosis.Libraries.Primitives.sign_exact
#print axioms Gnosis.Libraries.Word.exact
#print axioms Gnosis.Libraries.Control.exactPath
#print axioms Gnosis.Libraries.Execution.exact
#print axioms Gnosis.Libraries.Execution.selected
#print axioms Gnosis.Libraries.Execution.Evidence.peel
#print axioms Gnosis.Libraries.Execution.Evidence.decode
#print axioms Gnosis.Libraries.Execution.Evidence.encode
#print axioms Gnosis.Libraries.Execution.Evidence.exact
#print axioms Gnosis.Libraries.Evaluation.member
#print axioms Gnosis.Libraries.Evaluation.eval_zero
#print axioms Gnosis.Libraries.Evaluation.args_zero
#print axioms Gnosis.Libraries.Evaluation.nil
#print axioms Gnosis.Libraries.Evaluation.cons
#print axioms Gnosis.Libraries.Evaluation.literal
#print axioms Gnosis.Libraries.Evaluation.read
#print axioms Gnosis.Libraries.Evaluation.oneArg
#print axioms Gnosis.Libraries.Evaluation.twoArgs
#print axioms Gnosis.Libraries.Evaluation.stream
#print axioms Gnosis.Libraries.Evaluation.invalid
#print axioms Gnosis.Libraries.Streams.step_exact
#print axioms Gnosis.Libraries.Streams.trace_exact
#print axioms Gnosis.Libraries.Streams.trace_iff
#print axioms Gnosis.Libraries.Memory.Allocator.plus_exact
#print axioms Gnosis.Libraries.Memory.Allocator.times_exact
#print axioms Gnosis.Libraries.Memory.Allocator.size_exact
#print axioms Gnosis.Libraries.Memory.Allocator.includesPatch
#print axioms Gnosis.Libraries.Memory.Allocator.overwrite_iff
#print axioms Gnosis.Libraries.Memory.Allocator.replay_cons
#print axioms Gnosis.Libraries.Memory.Allocator.changed
#print axioms Gnosis.Libraries.Memory.Allocator.historyChanges
#print axioms Gnosis.Libraries.Memory.Allocator.heap_inj
#print axioms Gnosis.Libraries.Memory.Allocator.reply_inj
#print axioms Gnosis.Libraries.Memory.Allocator.answer_inj
#print axioms Gnosis.Libraries.Memory.Allocator.issue_exact
#print axioms Gnosis.Libraries.Memory.Allocator.edit_live
#print axioms Gnosis.Libraries.Memory.Allocator.edit_exact
#print axioms Gnosis.Libraries.Memory.Allocator.fetch_exact
#print axioms Gnosis.Libraries.Memory.Allocator.step_exact
#print axioms Gnosis.Libraries.Memory.Allocator.step_iff
#print axioms Gnosis.Libraries.Memory.Allocator.rejected
#print axioms Gnosis.Libraries.Memory.Allocator.trace_exact
#print axioms Gnosis.Libraries.Memory.Allocator.trace_iff
#print axioms Gnosis.Libraries.Memory.Allocator.trace_preserves
#print axioms Gnosis.Libraries.Memory.Allocator.after_free
#print axioms Gnosis.Libraries.Memory.Allocator.no_overrun
#print axioms Gnosis.Libraries.Memory.Output.includesComponents
#print axioms Gnosis.Libraries.Memory.Output.send_iff
#print axioms Gnosis.Libraries.Memory.byteInjective
#print axioms Gnosis.Libraries.Memory.encodeInjective
#print axioms Gnosis.Libraries.Memory.patch_exact
#print axioms Gnosis.Libraries.Memory.patch_iff
#print axioms Gnosis.Libraries.Memory.write_iff
#print axioms Gnosis.Libraries.Memory.write_bounds
#print axioms Gnosis.Libraries.Memory.split_write
#print axioms Gnosis.Libraries.Memory.unpack_iff
#print axioms Gnosis.Libraries.Memory.read_write
#print axioms Gnosis.Libraries.Memory.issued
#print axioms Gnosis.Libraries.Memory.fresh
#print axioms Gnosis.Libraries.Memory.newBlock
#print axioms Gnosis.Libraries.Memory.prior
#print axioms Gnosis.Libraries.Memory.update
#print axioms Gnosis.Libraries.Memory.other
#print axioms Gnosis.Libraries.Memory.write_exact
#print axioms Gnosis.Libraries.Memory.write_safe
#print axioms Gnosis.Libraries.Memory.outside
#print axioms Gnosis.Libraries.Memory.missing
#print axioms Gnosis.Libraries.Memory.free_exact
#print axioms Gnosis.Libraries.Memory.retired
#print axioms Gnosis.Libraries.Memory.calloc_exact
#print axioms Gnosis.Libraries.Memory.zeroed
#print axioms Gnosis.Libraries.Memory.resize_spec
#print axioms Gnosis.Libraries.Memory.realloc_exact
#print axioms Gnosis.Libraries.Memory.realloc_safe
#print axioms Gnosis.Libraries.Memory.read_exact
#print axioms Gnosis.Libraries.Memory.read_safe
#print axioms Gnosis.Libraries.Memory.Preserves.trans
#print axioms Gnosis.Libraries.Memory.preserves_issue
#print axioms Gnosis.Libraries.Memory.preserves_free
#print axioms Gnosis.Libraries.Memory.Change.preserves
#print axioms Gnosis.Libraries.Memory.Changes.preserves
#print axioms Gnosis.Libraries.Memory.outside_after
#print axioms Gnosis.Libraries.Memory.stale_after

#print axioms Gnosis.Libraries.Api.Body.positive
#print axioms Gnosis.Libraries.Api.Program.accepted
#print axioms Gnosis.Libraries.Api.Run.derive
#print axioms Gnosis.Libraries.Api.forward
#print axioms Gnosis.Libraries.Api.World.atUnit
#print axioms Gnosis.Libraries.Api.World.meaning
#print axioms Gnosis.Libraries.Api.adequateMode
#print axioms Gnosis.Libraries.Api.inverse
#print axioms Gnosis.Libraries.Api.adequate
#print axioms Gnosis.Libraries.Api.Run.map
#print axioms Gnosis.Libraries.Api.transport
#print axioms Gnosis.Libraries.Api.linkLeft
#print axioms Gnosis.Libraries.Api.linkRight
#print axioms Gnosis.Libraries.Api.World.withClaims
#print axioms Gnosis.Libraries.Api.World.tokenConsequence
#print axioms Gnosis.Libraries.Api.Store.pcm
#print axioms Gnosis.Libraries.Api.Store.exclusive
#print axioms Gnosis.Libraries.Api.Store.noCopy
#print axioms Gnosis.Libraries.Api.Store.noDiscard
#print axioms Gnosis.Libraries.Api.localStep
#print axioms Gnosis.Libraries.Api.frame
#print axioms Gnosis.Libraries.Api.guarded_iff
#print axioms Gnosis.Libraries.Api.guardedFrame
#print axioms Gnosis.Libraries.Api.framePath
#print axioms Gnosis.Libraries.Services.take_iff
#print axioms Gnosis.Libraries.Services.append_iff
#print axioms Gnosis.Libraries.Services.lookup_rule
#print axioms Gnosis.Libraries.Services.updateValue_rule
#print axioms Gnosis.Libraries.Services.updateNext_rule
#print axioms Gnosis.Libraries.Services.remove_rule
#print axioms Gnosis.Libraries.Services.openShape
#print axioms Gnosis.Libraries.Services.allocShape
#print axioms Gnosis.Libraries.Services.drawShape
#print axioms Gnosis.Libraries.Services.storeValueShape
#print axioms Gnosis.Libraries.Services.storeNextShape
#print axioms Gnosis.Libraries.Services.loadValueShape
#print axioms Gnosis.Libraries.Services.loadNextShape
#print axioms Gnosis.Libraries.Services.releaseShape
#print axioms Gnosis.Libraries.Services.closeShape
#print axioms Gnosis.Libraries.Services.writeShape
#print axioms Gnosis.Libraries.Services.dispatch
#print axioms Gnosis.Libraries.Services.trace_nil
#print axioms Gnosis.Libraries.Services.trace_cons

open Lean in
#eval show Lean.CoreM Unit from do
  let check := fun (allowed : List Name) (names : List Name) => do
    for name in names do
      let deps <- Lean.collectAxioms name
      for dep in deps.toList do
        unless allowed.contains dep do
          throwError "unexpected axiom {dep} in {name}"
  check [``propext]
    [``Gnosis.Libraries.Api.Body.positive,
     ``Gnosis.Libraries.Api.Program.accepted,
     ``Gnosis.Libraries.Api.Store.exclusive]
  check [``propext, ``Quot.sound]
    [``Gnosis.Libraries.Api.Run.derive,
     ``Gnosis.Libraries.Api.forward,
     ``Gnosis.Libraries.Api.World.atUnit,
     ``Gnosis.Libraries.Api.World.tokenConsequence,
     ``Gnosis.Libraries.Api.Store.pcm,
     ``Gnosis.Libraries.Api.Store.noCopy,
     ``Gnosis.Libraries.Api.Store.noDiscard,
     ``Gnosis.Libraries.Services.append_iff,
     ``Gnosis.Libraries.Services.lookup_rule,
     ``Gnosis.Libraries.Services.updateValue_rule,
     ``Gnosis.Libraries.Services.updateNext_rule,
     ``Gnosis.Libraries.Services.remove_rule,
     ``Gnosis.Libraries.Services.openShape,
     ``Gnosis.Libraries.Services.allocShape,
     ``Gnosis.Libraries.Services.storeValueShape,
     ``Gnosis.Libraries.Services.storeNextShape,
     ``Gnosis.Libraries.Services.loadValueShape,
     ``Gnosis.Libraries.Services.loadNextShape,
     ``Gnosis.Libraries.Services.releaseShape,
     ``Gnosis.Libraries.Services.writeShape,
     ``Gnosis.Libraries.Services.dispatch,
     ``Gnosis.Libraries.Services.trace_nil,
     ``Gnosis.Libraries.Services.trace_cons]
  check [``propext, ``Classical.choice, ``Quot.sound]
    [``Gnosis.Libraries.Api.World.meaning,
     ``Gnosis.Libraries.Api.adequateMode,
     ``Gnosis.Libraries.Api.inverse,
     ``Gnosis.Libraries.Api.adequate,
     ``Gnosis.Libraries.Api.transport,
     ``Gnosis.Libraries.Api.linkLeft,
     ``Gnosis.Libraries.Api.linkRight,
     ``Gnosis.Libraries.Api.World.withClaims,
     ``Gnosis.Libraries.Api.guarded_iff,
     ``Gnosis.Libraries.Api.guardedFrame,
     ``Gnosis.Libraries.Services.take_iff,
     ``Gnosis.Libraries.Services.drawShape,
     ``Gnosis.Libraries.Services.closeShape]
  check []
    [``Gnosis.Libraries.Api.Run.map,
     ``Gnosis.Libraries.Api.localStep,
     ``Gnosis.Libraries.Api.frame,
     ``Gnosis.Libraries.Api.framePath]
  check [``propext]
    [``Gnosis.Libraries.Memory.byteInjective,
     ``Gnosis.Libraries.Memory.encodeInjective,
     ``Gnosis.Libraries.Memory.calloc_exact]
  check [``propext, ``Classical.choice, ``Quot.sound]
    [``Gnosis.Libraries.Memory.patch_exact,
     ``Gnosis.Libraries.Memory.patch_iff,
     ``Gnosis.Libraries.Memory.write_iff,
     ``Gnosis.Libraries.Memory.write_bounds,
     ``Gnosis.Libraries.Memory.split_write,
     ``Gnosis.Libraries.Memory.read_write,
     ``Gnosis.Libraries.Memory.issued,
     ``Gnosis.Libraries.Memory.newBlock,
     ``Gnosis.Libraries.Memory.prior,
     ``Gnosis.Libraries.Memory.update,
     ``Gnosis.Libraries.Memory.other,
     ``Gnosis.Libraries.Memory.write_exact,
     ``Gnosis.Libraries.Memory.write_safe,
     ``Gnosis.Libraries.Memory.missing,
     ``Gnosis.Libraries.Memory.free_exact,
     ``Gnosis.Libraries.Memory.retired,
     ``Gnosis.Libraries.Memory.zeroed,
     ``Gnosis.Libraries.Memory.resize_spec,
     ``Gnosis.Libraries.Memory.realloc_exact,
     ``Gnosis.Libraries.Memory.realloc_safe,
     ``Gnosis.Libraries.Memory.read_exact,
     ``Gnosis.Libraries.Memory.read_safe,
     ``Gnosis.Libraries.Memory.preserves_issue,
     ``Gnosis.Libraries.Memory.preserves_free,
     ``Gnosis.Libraries.Memory.Change.preserves,
     ``Gnosis.Libraries.Memory.Changes.preserves,
     ``Gnosis.Libraries.Memory.outside_after,
     ``Gnosis.Libraries.Memory.stale_after]
  check [``propext, ``Quot.sound]
    [``Gnosis.Libraries.Memory.unpack_iff]
  check [``propext, ``Classical.choice]
    [``Gnosis.Libraries.Memory.fresh,
     ``Gnosis.Libraries.Memory.outside,
     ``Gnosis.Libraries.Memory.Preserves.trans]
  check [``propext, ``Classical.choice, ``Quot.sound]
    [``Gnosis.Libraries.Primitives.take_exact,
      ``Gnosis.Libraries.Primitives.sign_exact,
      ``Gnosis.Libraries.Word.exact,
      ``Gnosis.Libraries.Control.exactPath,
      ``Gnosis.Libraries.Execution.exact,
      ``Gnosis.Libraries.Execution.selected,
      ``Gnosis.Libraries.Execution.Evidence.peel,
      ``Gnosis.Libraries.Execution.Evidence.decode,
      ``Gnosis.Libraries.Execution.Evidence.encode,
      ``Gnosis.Libraries.Execution.Evidence.exact,
      ``Gnosis.Libraries.Evaluation.member,
      ``Gnosis.Libraries.Evaluation.eval_zero,
      ``Gnosis.Libraries.Evaluation.args_zero,
      ``Gnosis.Libraries.Evaluation.nil,
      ``Gnosis.Libraries.Evaluation.cons,
      ``Gnosis.Libraries.Evaluation.literal,
      ``Gnosis.Libraries.Evaluation.read,
      ``Gnosis.Libraries.Evaluation.oneArg,
      ``Gnosis.Libraries.Evaluation.twoArgs,
      ``Gnosis.Libraries.Evaluation.stream,
      ``Gnosis.Libraries.Evaluation.invalid,
     ``Gnosis.Libraries.Streams.step_exact,
     ``Gnosis.Libraries.Streams.trace_exact,
     ``Gnosis.Libraries.Streams.trace_iff,
     ``Gnosis.Libraries.Memory.Allocator.plus_exact,
     ``Gnosis.Libraries.Memory.Allocator.times_exact,
     ``Gnosis.Libraries.Memory.Allocator.size_exact,
     ``Gnosis.Libraries.Memory.Allocator.overwrite_iff,
     ``Gnosis.Libraries.Memory.Allocator.replay_cons,
     ``Gnosis.Libraries.Memory.Allocator.changed,
     ``Gnosis.Libraries.Memory.Allocator.historyChanges,
     ``Gnosis.Libraries.Memory.Allocator.issue_exact,
     ``Gnosis.Libraries.Memory.Allocator.edit_live,
     ``Gnosis.Libraries.Memory.Allocator.edit_exact,
     ``Gnosis.Libraries.Memory.Allocator.fetch_exact,
     ``Gnosis.Libraries.Memory.Allocator.step_exact,
     ``Gnosis.Libraries.Memory.Allocator.step_iff,
     ``Gnosis.Libraries.Memory.Allocator.rejected,
     ``Gnosis.Libraries.Memory.Allocator.trace_exact,
     ``Gnosis.Libraries.Memory.Allocator.trace_iff,
     ``Gnosis.Libraries.Memory.Allocator.trace_preserves,
     ``Gnosis.Libraries.Memory.Allocator.after_free,
     ``Gnosis.Libraries.Memory.Allocator.no_overrun,
     ``Gnosis.Libraries.Memory.Output.send_iff]
  check [``propext, ``Classical.choice]
    [``Gnosis.Libraries.Memory.Allocator.includesPatch,
     ``Gnosis.Libraries.Memory.Output.includesComponents]
  check [``propext]
    [``Gnosis.Libraries.Memory.Allocator.heap_inj,
     ``Gnosis.Libraries.Memory.Allocator.reply_inj,
     ``Gnosis.Libraries.Memory.Allocator.answer_inj]
  logInfo "Checked byte memory axiom bounds."
  logInfo "Checked logical API axiom bounds."
