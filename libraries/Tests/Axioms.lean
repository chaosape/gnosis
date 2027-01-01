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
#print axioms Gnosis.Libraries.Lexical.different
#print axioms Gnosis.Libraries.Lexical.readNil
#print axioms Gnosis.Libraries.Lexical.readCons
#print axioms Gnosis.Libraries.Lexical.writeNil
#print axioms Gnosis.Libraries.Lexical.writeCons
#print axioms Gnosis.Libraries.Lexical.rows_iff
#print axioms Gnosis.Libraries.Statements.eval
#print axioms Gnosis.Libraries.Statements.pop_iff
#print axioms Gnosis.Libraries.Statements.zero
#print axioms Gnosis.Libraries.Statements.missing
#print axioms Gnosis.Libraries.Statements.bindAt
#print axioms Gnosis.Libraries.Statements.localAt
#print axioms Gnosis.Libraries.Statements.assignAt
#print axioms Gnosis.Libraries.Statements.effectAt
#print axioms Gnosis.Libraries.Statements.discardAt
#print axioms Gnosis.Libraries.Statements.returnAt
#print axioms Gnosis.Libraries.Statements.branchAt
#print axioms Gnosis.Libraries.Statements.whileAt
#print axioms Gnosis.Libraries.Statements.seqAt
#print axioms Gnosis.Libraries.Statements.invokeOneAt
#print axioms Gnosis.Libraries.Api.Evidence.sound
#print axioms Gnosis.Libraries.Api.Evidence.complete
#print axioms Gnosis.Libraries.Api.Evidence.replay_iff
#print axioms Gnosis.Libraries.Requests.unit
#print axioms Gnosis.Libraries.Requests.i32
#print axioms Gnosis.Libraries.Requests.i64
#print axioms Gnosis.Libraries.InputView.pick
#print axioms Gnosis.Libraries.InputView.length
#print axioms Gnosis.Libraries.InputView.exact
#print axioms Gnosis.Libraries.Statements.invokeAt
#print axioms Gnosis.Libraries.Statements.loopZero
#print axioms Gnosis.Libraries.Statements.loopStep
#print axioms Gnosis.Libraries.Statements.Completion.natural_iff
#print axioms Gnosis.Libraries.Statements.Completion.exact
#print axioms Gnosis.Libraries.Scalar.natural
#print axioms Gnosis.Libraries.Scalar.double
#print axioms Gnosis.Libraries.Scalar.add
#print axioms Gnosis.Libraries.Scalar.le
#print axioms Gnosis.Libraries.Scalar.unsigned
#print axioms Gnosis.Libraries.Scalar.signed
#print axioms Gnosis.Libraries.Scalar.atWord
#print axioms Gnosis.Libraries.Operators.accept
#print axioms Gnosis.Libraries.Operators.invert_iff
#print axioms Gnosis.Libraries.Operators.null_iff
#print axioms Gnosis.Libraries.Operators.arith_iff
#print axioms Gnosis.Libraries.Operators.neg_iff
#print axioms Gnosis.Libraries.Operators.widen_iff
#print axioms Gnosis.Libraries.Operators.sign_iff
#print axioms Gnosis.Libraries.Operators.signCase
#print axioms Gnosis.Libraries.Operators.compare_iff
#print axioms Gnosis.Libraries.Operators.compareCase
#print axioms Gnosis.Libraries.Effects.exact
#print axioms Gnosis.Libraries.Effects.peel
#print axioms Gnosis.Libraries.Memory.Buffer.peel
#print axioms Gnosis.Libraries.Memory.Buffer.exact
#print axioms Gnosis.Libraries.Memory.Channel.code_inj
#print axioms Gnosis.Libraries.Memory.Channel.chunk
#print axioms Gnosis.Libraries.Memory.Channel.span
#print axioms Gnosis.Libraries.Memory.Channel.latest
#print axioms Gnosis.Libraries.Memory.Channel.Access.room
#print axioms Gnosis.Libraries.Memory.Channel.Access.window_iff
#print axioms Gnosis.Libraries.Memory.Transfers.exact
#print axioms Gnosis.Libraries.Memory.Buffered.exact
#print axioms Gnosis.Libraries.Output.strict
#print axioms Gnosis.Libraries.Output.empty
#print axioms Gnosis.Libraries.Output.diagnostic
#print axioms Gnosis.Libraries.Output.put
#print axioms Gnosis.Libraries.Arguments.code_inj
#print axioms Gnosis.Libraries.Arguments.lookup
#print axioms Gnosis.Libraries.Arguments.peel
#print axioms Gnosis.Libraries.Arguments.reply
#print axioms Gnosis.Libraries.Arguments.exact
#print axioms Gnosis.Libraries.Arguments.read_present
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
#print axioms Gnosis.Libraries.Api.Shares.pcm
#print axioms Gnosis.Libraries.Api.Shares.whole_iff
#print axioms Gnosis.Libraries.Api.Shares.partition
#print axioms Gnosis.Libraries.Api.Shares.agree
#print axioms Gnosis.Libraries.Api.Shares.exclusive
#print axioms Gnosis.Libraries.Api.Shares.noCopy
#print axioms Gnosis.Libraries.Api.Shares.stable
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
     ``Gnosis.Libraries.Api.Shares.pcm,
     ``Gnosis.Libraries.Api.Shares.whole_iff,
     ``Gnosis.Libraries.Api.Shares.partition,
     ``Gnosis.Libraries.Api.Shares.agree,
     ``Gnosis.Libraries.Api.Shares.exclusive,
     ``Gnosis.Libraries.Api.Shares.noCopy,
     ``Gnosis.Libraries.Api.Shares.stable,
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
      ``Gnosis.Libraries.Lexical.different,
      ``Gnosis.Libraries.Lexical.readNil,
      ``Gnosis.Libraries.Lexical.readCons,
      ``Gnosis.Libraries.Lexical.writeNil,
      ``Gnosis.Libraries.Lexical.writeCons,
      ``Gnosis.Libraries.Lexical.rows_iff,
      ``Gnosis.Libraries.Statements.eval,
      ``Gnosis.Libraries.Statements.pop_iff,
      ``Gnosis.Libraries.Statements.zero,
      ``Gnosis.Libraries.Statements.missing,
      ``Gnosis.Libraries.Statements.bindAt,
      ``Gnosis.Libraries.Statements.localAt,
      ``Gnosis.Libraries.Statements.assignAt,
      ``Gnosis.Libraries.Statements.effectAt,
      ``Gnosis.Libraries.Statements.discardAt,
      ``Gnosis.Libraries.Statements.returnAt,
      ``Gnosis.Libraries.Statements.branchAt,
      ``Gnosis.Libraries.Statements.whileAt,
      ``Gnosis.Libraries.Statements.seqAt,
      ``Gnosis.Libraries.Statements.invokeOneAt,
      ``Gnosis.Libraries.Api.Evidence.sound,
      ``Gnosis.Libraries.Api.Evidence.complete,
      ``Gnosis.Libraries.Api.Evidence.replay_iff,
      ``Gnosis.Libraries.Requests.unit,
      ``Gnosis.Libraries.Requests.i32,
      ``Gnosis.Libraries.Requests.i64,
      ``Gnosis.Libraries.InputView.pick,
      ``Gnosis.Libraries.InputView.length,
      ``Gnosis.Libraries.InputView.exact,
      ``Gnosis.Libraries.Statements.invokeAt,
      ``Gnosis.Libraries.Statements.loopZero,
      ``Gnosis.Libraries.Statements.loopStep,
      ``Gnosis.Libraries.Statements.Completion.natural_iff,
      ``Gnosis.Libraries.Statements.Completion.exact,
      ``Gnosis.Libraries.Scalar.natural,
      ``Gnosis.Libraries.Scalar.double,
      ``Gnosis.Libraries.Scalar.add,
      ``Gnosis.Libraries.Scalar.le,
      ``Gnosis.Libraries.Scalar.unsigned,
      ``Gnosis.Libraries.Scalar.signed,
      ``Gnosis.Libraries.Scalar.atWord,
      ``Gnosis.Libraries.Operators.accept,
      ``Gnosis.Libraries.Operators.invert_iff,
      ``Gnosis.Libraries.Operators.null_iff,
      ``Gnosis.Libraries.Operators.arith_iff,
      ``Gnosis.Libraries.Operators.neg_iff,
      ``Gnosis.Libraries.Operators.widen_iff,
      ``Gnosis.Libraries.Operators.sign_iff,
      ``Gnosis.Libraries.Operators.signCase,
      ``Gnosis.Libraries.Operators.compare_iff,
      ``Gnosis.Libraries.Operators.compareCase,
      ``Gnosis.Libraries.Effects.exact,
      ``Gnosis.Libraries.Effects.peel,
      ``Gnosis.Libraries.Memory.Buffer.peel,
      ``Gnosis.Libraries.Memory.Buffer.exact,
      ``Gnosis.Libraries.Memory.Channel.code_inj,
      ``Gnosis.Libraries.Memory.Channel.chunk,
      ``Gnosis.Libraries.Memory.Channel.span,
      ``Gnosis.Libraries.Memory.Channel.latest,
      ``Gnosis.Libraries.Memory.Channel.Access.room,
      ``Gnosis.Libraries.Memory.Channel.Access.window_iff,
      ``Gnosis.Libraries.Memory.Transfers.exact,
      ``Gnosis.Libraries.Memory.Buffered.exact,
      ``Gnosis.Libraries.Output.strict,
      ``Gnosis.Libraries.Output.empty,
      ``Gnosis.Libraries.Output.diagnostic,
      ``Gnosis.Libraries.Output.put,
      ``Gnosis.Libraries.Arguments.code_inj,
      ``Gnosis.Libraries.Arguments.lookup,
      ``Gnosis.Libraries.Arguments.peel,
      ``Gnosis.Libraries.Arguments.reply,
      ``Gnosis.Libraries.Arguments.exact,
      ``Gnosis.Libraries.Arguments.read_present,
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
