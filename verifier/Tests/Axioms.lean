import Lean.Elab.Command
import Verifier.ApiTrace
import Verifier.EntryAgreement
import Verifier.ExpressionDepth
import Verifier.StreamWorkflow
import Verifier.StreamGuarantee
import Verifier.ProgramEmbedding
import Verifier.StreamReplay

#print axioms Gnosis.Verifier.ApiEmbedding.invariantClosed
#print axioms Gnosis.Verifier.ApiEmbedding.sequent_iff
#print axioms Gnosis.Verifier.ProgramEmbedding.run_iff
#print axioms Gnosis.Verifier.ApiEmbedding.quoted_iff
#print axioms Gnosis.Verifier.ApiEmbedding.agreement
#print axioms Gnosis.Verifier.ProgramEmbedding.quotedRun_iff
#print axioms Gnosis.Verifier.Stream.Copy.Sequent.holds_iff
#print axioms Gnosis.Verifier.Stream.Copy.Derived.quoted
#print axioms Gnosis.Verifier.Stream.Transfer.balance
#print axioms Gnosis.Verifier.Stream.Checked.accounting
#print axioms Gnosis.Verifier.Stream.Checked.execution
#print axioms Gnosis.Verifier.Stream.Replay.CheckedAll.member
#print axioms Gnosis.Verifier.Stream.Replay.Result.replay
#print axioms Gnosis.Verifier.Stream.Copy.Drain.iterates
#print axioms Gnosis.Verifier.Stream.Copy.Reads.iterates
#print axioms Gnosis.Verifier.Stream.Copy.Inputs.iterates
#print axioms Gnosis.Verifier.Stream.Copy.Session.execution
#print axioms Gnosis.Verifier.Stream.Copy.Session.executionOfEntry
#print axioms Gnosis.Verifier.Stream.Copy.Session.induction
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Supported.induct
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Supported.reflect
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.ground_iff
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.inductionProof
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.code_injective
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.noInvariant
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Supported.specialize
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Proves.induct
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Proves.closed
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Proves.claim
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.proves_iff
#print axioms Gnosis.Verifier.Stream.Copy.Session.iff_proves
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.drainInduction
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.readInduction
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.inputCases
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.inputsInduction
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.sessionCases
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Admitted.entryPath
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Admitted.descriptors
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Admitted.safe
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Admitted.memory
#print axioms Gnosis.Verifier.Stream.Copy.VerifiedContract.copyFromProof
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Reading.prepend
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.stdin
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.files
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.refusal
#print axioms Gnosis.Verifier.Stream.Copy.VerifiedContract.witnesses
#print axioms Gnosis.Verifier.Stream.Copy.Emitted.sourceGuaranteeR
#print axioms Gnosis.Verifier.Stream.Copy.Policy.session_iff
#print axioms Gnosis.Verifier.Stream.Copy.Policy.check
#print axioms Gnosis.Verifier.Stream.Copy.Policy.Equivalent.iff_session
#print axioms Gnosis.Verifier.Stream.Copy.Session.memory
#print axioms Gnosis.Verifier.Stream.Copy.Tree.check
#print axioms Gnosis.Verifier.Reason.Law.valid
#print axioms Gnosis.Verifier.Reason.Formula.meaning
#print axioms Gnosis.Verifier.Reason.Proves.sound
#print axioms Gnosis.Verifier.Reason.Evidence.check
#print axioms Gnosis.Verifier.Stream.Copy.Branches.closed
#print axioms Gnosis.Verifier.Stream.Copy.checkFact
#print axioms Gnosis.Verifier.Stream.Copy.bufferedCopy
#print axioms Gnosis.Verifier.Stream.Copy.Induction.check
#print axioms Gnosis.Verifier.Stream.Copy.verify
#print axioms Gnosis.Verifier.Flow.quoted_iff
#print axioms Gnosis.Verifier.Flow.linked_iff
#print axioms Gnosis.Verifier.ApiEmbedding.invariantClosedAt
#print axioms Gnosis.Verifier.ApiEmbedding.reflectAt
#print axioms Gnosis.Verifier.ApiEmbedding.reflectGround
#print axioms Gnosis.Verifier.Flow.PathWitness.introduce
#print axioms Gnosis.Verifier.Flow.PathWitness.extract
#print axioms Gnosis.Verifier.Flow.PathWitness.ofRun
#print axioms Gnosis.Verifier.Flow.PathWitness.toRun
#print axioms Gnosis.Verifier.Flow.PathWitness.exact
#print axioms Gnosis.Verifier.Flow.PathWitness.separates
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Supported.realize
#print axioms Gnosis.Verifier.Stream.Copy.Resource.travel_iff
#print axioms Gnosis.Verifier.Stream.Copy.Resource.point_injective
#print axioms Gnosis.Verifier.Stream.Copy.Resource.exact
#print axioms Gnosis.Verifier.Stream.Copy.Joint.point_injective
#print axioms Gnosis.Verifier.Stream.Copy.Joint.request_injective
#print axioms Gnosis.Verifier.Stream.Copy.Joint.dataEq_sound
#print axioms Gnosis.Verifier.Stream.Copy.Joint.introduce
#print axioms Gnosis.Verifier.Stream.Copy.Joint.Checked.project
#print axioms Gnosis.Verifier.Stream.Copy.Joint.checked_iff
#print axioms Gnosis.Verifier.Stream.Copy.Joint.interpreter_iff
#print axioms Gnosis.Verifier.Stream.Copy.Joint.Checked.allReturns
#print axioms Gnosis.Verifier.Stream.Copy.Joint.accounting_iff
#print axioms Gnosis.Verifier.Stream.Copy.Joint.combined_iff
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Admitted.accounted
#print axioms Gnosis.Verifier.Stream.Copy.Joint.Checked.combine
#print axioms Gnosis.Verifier.Stream.Copy.VerifiedContract.joint_iff
#print axioms Gnosis.Verifier.Stream.Copy.Emitted.jointAgreement
#print axioms Gnosis.Verifier.Stream.Copy.Emitted.combinedAgreement
#print axioms Gnosis.Verifier.Flow.run_iff
#print axioms Gnosis.Verifier.Stream.Primitive.call_injective
#print axioms Gnosis.Verifier.Stream.Primitive.require_iff
#print axioms Gnosis.Verifier.Stream.Embedded.validRead
#print axioms Gnosis.Verifier.Stream.Embedded.validUnary
#print axioms Gnosis.Verifier.Stream.Embedded.validBinary
#print axioms Gnosis.Verifier.Stream.Embedded.result_iff
#print axioms Gnosis.Verifier.Stream.Embedded.reply_iff
#print axioms Gnosis.Verifier.Stream.Embedded.decode
#print axioms Gnosis.Verifier.Stream.Embedded.encode
#print axioms Gnosis.Verifier.Stream.Embedded.consumes
#print axioms Gnosis.Verifier.Stream.Embedded.eval_iff
#print axioms Gnosis.Verifier.Stream.Embedded.args_iff
#print axioms Gnosis.Verifier.Stream.Embedded.exact
#print axioms Gnosis.Verifier.Stream.Embedded.exactArgs
#print axioms Gnosis.Verifier.Stream.Embedded.failure
#print axioms Gnosis.Verifier.Stream.Embedded.sufficient
#print axioms Gnosis.Verifier.Stream.Embedded.atDepth
#print axioms Gnosis.Verifier.Stream.Embedded.rejected
#print axioms Gnosis.Verifier.Stream.quotedExpression_iff
#print axioms Gnosis.Verifier.Stream.Calculates.quoted
#print axioms Gnosis.Verifier.Stream.QuotedExpression.exact
#print axioms Gnosis.Verifier.Stream.Fragment.complete
#print axioms Gnosis.Verifier.Stream.Runs.exact
#print axioms Gnosis.Verifier.Stream.Runs.bounded
#print axioms Gnosis.Verifier.Stream.Runs.unique
#print axioms Gnosis.Verifier.Stream.Copy.entrySuccess
#print axioms Gnosis.Verifier.Stream.Copy.EntryPath.exact
#print axioms Gnosis.Verifier.Stream.Copy.EntryPath.allReturns
#print axioms Gnosis.Verifier.Stream.Copy.mainFragment
#print axioms Gnosis.Verifier.Stream.Copy.program_exact
#print axioms Gnosis.Verifier.Stream.Fragment.transport
#print axioms Gnosis.Verifier.Stream.Copy.SupportedEntry.ofControl
#print axioms Gnosis.Verifier.Stream.Copy.SupportedEntry.exact
#print axioms Gnosis.Verifier.Stream.Copy.Emitted.entryAgreement
#print axioms Gnosis.Verifier.Flow.loopInduction
#print axioms Gnosis.Verifier.Flow.associated
#print axioms Gnosis.Verifier.Stream.Local.read_iff
#print axioms Gnosis.Verifier.Stream.Local.write_iff
#print axioms Gnosis.Verifier.Stream.Primitive.take_iff
#print axioms Gnosis.Verifier.Stream.Primitive.receive_iff
#print axioms Gnosis.Verifier.Stream.Primitive.test_iff
#print axioms Gnosis.Verifier.Stream.Primitive.unary_iff
#print axioms Gnosis.Verifier.Stream.Word.add32_iff
#print axioms Gnosis.Verifier.Stream.Word.sub32_iff
#print axioms Gnosis.Verifier.Stream.Word.add64_iff
#print axioms Gnosis.Verifier.Stream.Word.sub64_iff
#print axioms Gnosis.Verifier.Stream.exactEvaluation
#print axioms Gnosis.Verifier.Stream.weaken
#print axioms Gnosis.Verifier.Stream.restrict
#print axioms Gnosis.Verifier.Stream.Calculates.usingService
#print axioms Gnosis.Verifier.Stream.Supplies.cons
#print axioms Gnosis.Verifier.Stream.Calculates.invoke
#print axioms Gnosis.Verifier.Stream.Calculates.unary
#print axioms Gnosis.Verifier.Stream.Calculates.binary
#print axioms Gnosis.Verifier.Stream.Copy.Session.body
#print axioms Gnosis.Verifier.Stream.Calculates.exact
#print axioms Gnosis.Verifier.Stream.Runs.sound
#print axioms Gnosis.Verifier.Stream.Runs.transport
#print axioms Gnosis.Verifier.Stream.Copy.EntryPath.sound
#print axioms Gnosis.Verifier.Stream.Copy.Session.entryPath
#print axioms Gnosis.Verifier.Stream.Copy.descriptors_iff
#print axioms Gnosis.Verifier.Stream.Copy.Session.descriptors
#print axioms Gnosis.Verifier.Stream.Copy.Session.safe
#print axioms Gnosis.Verifier.Stream.Copy.Safe.prefix
#print axioms Gnosis.Verifier.Stream.Copy.VerifiedContract.copy
#print axioms Gnosis.Verifier.Stream.Copy.Verified.copy
#print axioms Gnosis.Verifier.Stream.Copy.Verified.emit
#print axioms Gnosis.Verifier.Stream.Copy.Emitted.sourceGuarantee
#print axioms Gnosis.Verifier.Stream.Copy.Verified.sound
#print axioms Gnosis.Verifier.Stream.Copy.Verified.everyContract
#print axioms Gnosis.Verifier.Stream.Copy.VerifiedContract.stdin
#print axioms Gnosis.Verifier.Stream.Copy.VerifiedContract.files

#print axioms Gnosis.Verifier.checkEvidence_sound
#print axioms Gnosis.Verifier.VerifiedExecution.slTrace
#print axioms Gnosis.Verifier.VerifiedExecution.slTrace_iff
#print axioms Gnosis.Verifier.VerifiedExecution.framedTrace

open Lean in
#eval show Lean.CoreM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Gnosis.Verifier.ApiEmbedding.invariantClosed,
      ``Gnosis.Verifier.ApiEmbedding.sequent_iff,
      ``Gnosis.Verifier.ProgramEmbedding.run_iff,
      ``Gnosis.Verifier.ApiEmbedding.quoted_iff,
      ``Gnosis.Verifier.ApiEmbedding.agreement,
      ``Gnosis.Verifier.ProgramEmbedding.quotedRun_iff,
      ``Gnosis.Verifier.Stream.Copy.Sequent.holds_iff,
      ``Gnosis.Verifier.Stream.Copy.Derived.quoted,
      ``Gnosis.Verifier.Stream.Transfer.balance,
      ``Gnosis.Verifier.Stream.Checked.accounting,
      ``Gnosis.Verifier.Stream.Checked.execution,
      ``Gnosis.Verifier.Stream.Replay.CheckedAll.member,
      ``Gnosis.Verifier.Stream.Replay.Result.replay,
      ``Gnosis.Verifier.Stream.Copy.Drain.iterates,
      ``Gnosis.Verifier.Stream.Copy.Reads.iterates,
      ``Gnosis.Verifier.Stream.Copy.Inputs.iterates,
      ``Gnosis.Verifier.Stream.Copy.Session.execution,
      ``Gnosis.Verifier.Stream.Copy.Session.executionOfEntry,
      ``Gnosis.Verifier.Stream.Copy.Session.induction,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Supported.induct,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Supported.reflect,
      ``Gnosis.Verifier.Stream.Copy.Protocol.ground_iff,
      ``Gnosis.Verifier.Stream.Copy.Protocol.inductionProof,
      ``Gnosis.Verifier.Stream.Copy.Protocol.code_injective,
      ``Gnosis.Verifier.Stream.Copy.Protocol.noInvariant,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Supported.specialize,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Proves.induct,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Proves.closed,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Proves.claim,
      ``Gnosis.Verifier.Stream.Copy.Protocol.proves_iff,
      ``Gnosis.Verifier.Stream.Copy.Session.iff_proves,
      ``Gnosis.Verifier.Stream.Copy.Protocol.drainInduction,
      ``Gnosis.Verifier.Stream.Copy.Protocol.readInduction,
      ``Gnosis.Verifier.Stream.Copy.Protocol.inputCases,
      ``Gnosis.Verifier.Stream.Copy.Protocol.inputsInduction,
      ``Gnosis.Verifier.Stream.Copy.Protocol.sessionCases,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Admitted.entryPath,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Admitted.descriptors,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Admitted.safe,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Admitted.memory,
      ``Gnosis.Verifier.Stream.Copy.VerifiedContract.copyFromProof,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Reading.prepend,
      ``Gnosis.Verifier.Stream.Copy.Protocol.stdin,
      ``Gnosis.Verifier.Stream.Copy.Protocol.files,
      ``Gnosis.Verifier.Stream.Copy.Protocol.refusal,
      ``Gnosis.Verifier.Stream.Copy.VerifiedContract.witnesses,
      ``Gnosis.Verifier.Stream.Copy.Emitted.sourceGuaranteeR,
      ``Gnosis.Verifier.Stream.Copy.Policy.session_iff,
      ``Gnosis.Verifier.Stream.Copy.Policy.check,
      ``Gnosis.Verifier.Stream.Copy.Policy.Equivalent.iff_session,
      ``Gnosis.Verifier.Stream.Copy.Session.memory,
      ``Gnosis.Verifier.Stream.Copy.Tree.check,
      ``Gnosis.Verifier.Reason.Law.valid,
      ``Gnosis.Verifier.Reason.Formula.meaning,
      ``Gnosis.Verifier.Reason.Proves.sound,
      ``Gnosis.Verifier.Reason.Evidence.check,
      ``Gnosis.Verifier.Stream.Copy.Branches.closed,
      ``Gnosis.Verifier.Stream.Copy.checkFact,
      ``Gnosis.Verifier.Stream.Copy.bufferedCopy,
      ``Gnosis.Verifier.Stream.Copy.Induction.check,
      ``Gnosis.Verifier.Stream.Copy.verify,
      ``Gnosis.Verifier.Flow.quoted_iff,
      ``Gnosis.Verifier.Flow.linked_iff,
      ``Gnosis.Verifier.ApiEmbedding.invariantClosedAt,
      ``Gnosis.Verifier.ApiEmbedding.reflectAt,
      ``Gnosis.Verifier.ApiEmbedding.reflectGround,
      ``Gnosis.Verifier.Flow.PathWitness.introduce,
      ``Gnosis.Verifier.Flow.PathWitness.extract,
      ``Gnosis.Verifier.Flow.PathWitness.ofRun,
      ``Gnosis.Verifier.Flow.PathWitness.toRun,
      ``Gnosis.Verifier.Flow.PathWitness.exact,
      ``Gnosis.Verifier.Flow.PathWitness.separates,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Supported.realize,
      ``Gnosis.Verifier.Stream.Copy.Resource.travel_iff,
      ``Gnosis.Verifier.Stream.Copy.Resource.point_injective,
      ``Gnosis.Verifier.Stream.Copy.Resource.exact,
      ``Gnosis.Verifier.Stream.Copy.Joint.point_injective,
      ``Gnosis.Verifier.Stream.Copy.Joint.request_injective,
      ``Gnosis.Verifier.Stream.Copy.Joint.dataEq_sound,
      ``Gnosis.Verifier.Stream.Copy.Joint.introduce,
      ``Gnosis.Verifier.Stream.Copy.Joint.Checked.project,
      ``Gnosis.Verifier.Stream.Copy.Joint.checked_iff,
      ``Gnosis.Verifier.Stream.Copy.Joint.interpreter_iff,
      ``Gnosis.Verifier.Stream.Copy.Joint.Checked.allReturns,
      ``Gnosis.Verifier.Stream.Copy.Joint.accounting_iff,
      ``Gnosis.Verifier.Stream.Copy.Joint.combined_iff,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Admitted.accounted,
      ``Gnosis.Verifier.Stream.Copy.Joint.Checked.combine,
      ``Gnosis.Verifier.Stream.Copy.VerifiedContract.joint_iff,
      ``Gnosis.Verifier.Stream.Copy.Emitted.jointAgreement,
      ``Gnosis.Verifier.Stream.Copy.Emitted.combinedAgreement,
      ``Gnosis.Verifier.Flow.run_iff,
      ``Gnosis.Verifier.Stream.Primitive.call_injective,
      ``Gnosis.Verifier.Stream.Primitive.require_iff,
      ``Gnosis.Verifier.Stream.Embedded.validRead,
      ``Gnosis.Verifier.Stream.Embedded.validUnary,
      ``Gnosis.Verifier.Stream.Embedded.validBinary,
      ``Gnosis.Verifier.Stream.Embedded.result_iff,
      ``Gnosis.Verifier.Stream.Embedded.reply_iff,
      ``Gnosis.Verifier.Stream.Embedded.decode,
      ``Gnosis.Verifier.Stream.Embedded.encode,
      ``Gnosis.Verifier.Stream.Embedded.consumes,
      ``Gnosis.Verifier.Stream.Embedded.eval_iff,
      ``Gnosis.Verifier.Stream.Embedded.args_iff,
      ``Gnosis.Verifier.Stream.Embedded.exact,
      ``Gnosis.Verifier.Stream.Embedded.exactArgs,
      ``Gnosis.Verifier.Stream.Embedded.failure,
      ``Gnosis.Verifier.Stream.Embedded.sufficient,
      ``Gnosis.Verifier.Stream.Embedded.atDepth,
      ``Gnosis.Verifier.Stream.Embedded.rejected,
      ``Gnosis.Verifier.Stream.quotedExpression_iff,
      ``Gnosis.Verifier.Stream.Calculates.quoted,
      ``Gnosis.Verifier.Stream.QuotedExpression.exact,
      ``Gnosis.Verifier.Stream.Fragment.complete,
      ``Gnosis.Verifier.Stream.Runs.exact,
      ``Gnosis.Verifier.Stream.Runs.bounded,
      ``Gnosis.Verifier.Stream.Runs.unique,
      ``Gnosis.Verifier.Stream.Copy.entrySuccess,
      ``Gnosis.Verifier.Stream.Copy.EntryPath.exact,
      ``Gnosis.Verifier.Stream.Copy.EntryPath.allReturns,
      ``Gnosis.Verifier.Stream.Copy.mainFragment,
      ``Gnosis.Verifier.Stream.Copy.program_exact,
      ``Gnosis.Verifier.Stream.Fragment.transport,
      ``Gnosis.Verifier.Stream.Copy.SupportedEntry.ofControl,
      ``Gnosis.Verifier.Stream.Copy.SupportedEntry.exact,
      ``Gnosis.Verifier.Stream.Copy.Emitted.entryAgreement,
      ``Gnosis.Verifier.Flow.loopInduction,
      ``Gnosis.Verifier.Flow.associated,
      ``Gnosis.Verifier.Stream.Local.read_iff,
      ``Gnosis.Verifier.Stream.Local.write_iff,
      ``Gnosis.Verifier.Stream.Primitive.take_iff,
      ``Gnosis.Verifier.Stream.Primitive.receive_iff,
      ``Gnosis.Verifier.Stream.Primitive.test_iff,
      ``Gnosis.Verifier.Stream.Primitive.unary_iff,
      ``Gnosis.Verifier.Stream.Word.add32_iff,
      ``Gnosis.Verifier.Stream.Word.sub32_iff,
      ``Gnosis.Verifier.Stream.Word.add64_iff,
      ``Gnosis.Verifier.Stream.Word.sub64_iff,
      ``Gnosis.Verifier.Stream.exactEvaluation,
      ``Gnosis.Verifier.Stream.weaken,
      ``Gnosis.Verifier.Stream.restrict,
      ``Gnosis.Verifier.Stream.Calculates.usingService,
      ``Gnosis.Verifier.Stream.Supplies.cons,
      ``Gnosis.Verifier.Stream.Calculates.invoke,
      ``Gnosis.Verifier.Stream.Calculates.unary,
      ``Gnosis.Verifier.Stream.Calculates.binary,
      ``Gnosis.Verifier.Stream.Copy.Session.body,
      ``Gnosis.Verifier.Stream.Calculates.exact,
      ``Gnosis.Verifier.Stream.Runs.sound,
      ``Gnosis.Verifier.Stream.Runs.transport,
      ``Gnosis.Verifier.Stream.Copy.EntryPath.sound,
      ``Gnosis.Verifier.Stream.Copy.Session.entryPath,
      ``Gnosis.Verifier.Stream.Copy.descriptors_iff,
      ``Gnosis.Verifier.Stream.Copy.Session.descriptors,
      ``Gnosis.Verifier.Stream.Copy.Session.safe,
      ``Gnosis.Verifier.Stream.Copy.Safe.prefix,
      ``Gnosis.Verifier.Stream.Copy.VerifiedContract.copy,
      ``Gnosis.Verifier.Stream.Copy.Verified.copy,
      ``Gnosis.Verifier.Stream.Copy.Verified.emit,
      ``Gnosis.Verifier.Stream.Copy.Emitted.sourceGuarantee,
      ``Gnosis.Verifier.Stream.Copy.Verified.sound,
      ``Gnosis.Verifier.Stream.Copy.Verified.everyContract,
      ``Gnosis.Verifier.Stream.Copy.VerifiedContract.stdin,
      ``Gnosis.Verifier.Stream.Copy.VerifiedContract.files] do
    let dependencies <- Lean.collectAxioms name
    for dependency in dependencies.toList do
      unless allowed.contains dependency do
        throwError "unexpected axiom {dependency} in {name}"
  logInfo "Checked stream execution, sequents, induction and replay axiom bounds."
  let dependencies <- Lean.collectAxioms ``Gnosis.Verifier.checkEvidence_sound
  for dependency in dependencies.toList do
    unless allowed.contains dependency do
      throwError "unexpected axiom {dependency} in checkEvidence_sound"
  logInfo "Checked execution evidence soundness axiom bound."

  for name in [``Gnosis.Verifier.VerifiedExecution.slTrace,
      ``Gnosis.Verifier.VerifiedExecution.slTrace_iff,
      ``Gnosis.Verifier.VerifiedExecution.framedTrace] do
    let dependencies <- Lean.collectAxioms name
    for dependency in dependencies.toList do
      unless allowed.contains dependency do
        throwError "unexpected axiom {dependency} in {name}"
  logInfo "Checked execution trace axiom bounds."

-- The source path must be constructed without evaluating the program.
-- Only its separate soundness theorem compares it with the interpreter.
open Lean in
#eval show Lean.CoreM Unit from do
  let env <- getEnv
  let forbidden : List Name := [
    ``Gnosis.Language.evalExpr, ``Gnosis.Language.evalExprList,
    ``Gnosis.Language.evalUnary, ``Gnosis.Language.evalBinary,
    ``Gnosis.Language.evalBuiltin, ``Gnosis.Language.receive,
    ``Gnosis.Language.evalStmt, ``Gnosis.Language.executeWithFuel,
    ``Gnosis.Language.runWithFuel]
  let mut pending := [``Gnosis.Verifier.Stream.Copy.Session.entryPath,
    ``Gnosis.Verifier.Stream.Embedded.encode, ``Gnosis.Verifier.Stream.Embedded.decode,
    ``Gnosis.Verifier.Stream.Fragment.transport]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if seen.contains name then continue
    seen := seen.insert name
    if forbidden.any (fun f => f.isPrefixOf name) then
      throwError "stream path or its SL translation depends on the interpreter via {name}"
    let some decl := env.find? name | throwError "missing declaration {name}"
    pending := decl.type.getUsedConstants.toList ++ pending
    if let some value := decl.value? (allowOpaque := true) then
      pending := value.getUsedConstants.toList ++ pending
  logInfo "Checked independence of the stream path and SL translation from interpreter execution."
  -- Ensure the execution judgment itself still requires both SL queries.
  -- The introduction proofs may use typed expression lemmas to construct them.
  for (name, required) in [
      (``Gnosis.Verifier.Flow.Run, ``Gnosis.Verifier.Flow.Linked),
      (``Gnosis.Verifier.Flow.Linked, ``Gnosis.Libraries.Execution.runSlot),
      (``Gnosis.Verifier.Stream.QuotedExpression, ``Gnosis.Verifier.Stream.Embedded.Eval),
      (``Gnosis.Verifier.Stream.Embedded.Eval, ``Gnosis.Libraries.Evaluation.evalSlot),
      (``Gnosis.Verifier.Stream.Embedded.Eval, ``Gnosis.Verifier.Stream.Embedded.Checked)] do
    let some decl := env.find? name | throwError "missing declaration {name}"
    let some value := decl.value? | throwError "missing definition {name}"
    unless value.getUsedConstants.contains required do
      throwError "{name} has lost its dependency on {required}"
  let some (.inductInfo step) := env.find? ``Gnosis.Verifier.Stream.Step
    | throwError "missing stream step relation"
  for name in step.ctors do
    if name == ``Gnosis.Verifier.Stream.Step.leave then continue
    let some decl := env.find? name | throwError "missing step {name}"
    unless decl.type.getUsedConstants.contains ``Gnosis.Verifier.Stream.QuotedExpression do
      throwError "{name} does not require a quoted expression"
  logInfo "Checked the SL control and expression requirements of the stream judgment."

-- The R proof is used for the observable guarantees. Local tests may
-- only inspect node data. They cannot import the protocol as an oracle.
open Lean Gnosis.Verifier.Stream.Copy in
#eval show Lean.CoreM Unit from do
  let env <- getEnv
  let collect (root : Name) : Lean.CoreM NameSet := do
    let mut pending := [root]
    let mut seen : NameSet := {}
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      if seen.contains name then continue
      seen := seen.insert name
      let some decl := env.find? name | throwError "missing declaration {name}"
      pending := decl.type.getUsedConstants.toList ++ pending
      if let some value := decl.value? (allowOpaque := true) then
        pending := value.getUsedConstants.toList ++ pending
    return seen
  let syntaxDeps <- collect ``Protocol.inductionProof
  for name in [``Logic.Reasoning.Higher.Forces, ``Logic.Reasoning.Higher.Derives.soundness,
      ``Session, ``Protocol.Valid] do
    if syntaxDeps.contains name then throwError "R induction depends on {name}"
  let localDeps <- collect ``Protocol.Valid
  for name in [``Drain, ``Reads, ``Input, ``Inputs, ``Session, ``Protocol.Node.claim,
      ``Logic.Reasoning.Higher.Derives] do
    if localDeps.contains name then throwError "local session tests depend on {name}"
  for root in [``Protocol.Admitted.entryPath, ``Protocol.Admitted.descriptors,
      ``Protocol.Admitted.memory, ``Protocol.Admitted.safe, ``Protocol.Proves.closed,
      ``checkFact, ``Emitted.sourceGuaranteeR, ``Emitted.sourceGuarantee] do
    let deps <- collect root
    unless deps.contains ``Protocol.inductionProof do
      throwError "{root} does not use R session induction"
    for name in [``Session.induction, ``Protocol.Proves.claim, ``Protocol.Supported.reflect] do
      if deps.contains name then throwError "{root} uses {name}"
  for name in [``Protocol.inductionProof, ``Protocol.Supported.specialize] do
    for axiomName in (<- Lean.collectAxioms name).toList do
      unless [``propext, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in the R proof {name}"
  logInfo "Checked the R induction proof, local facts and use in the source guarantees."

  for root in [``Joint.Local, ``Resource.Local, ``Gnosis.Libraries.Execution.Evidence.Valid] do
    let deps <- collect root
    for name in [``Gnosis.Verifier.Flow.Run, ``EntryPath, ``Path, ``MemorySteps, ``Safe,
        ``Session, ``Protocol.Admitted, ``Gnosis.Language.executeWithFuel] do
      if deps.contains name then throwError "local evidence {root} assumes {name}"
  let joint <- collect ``Joint.combined_iff
  for name in [``Gnosis.Language.executeWithFuel, ``Gnosis.Language.evalStmt,
      ``Gnosis.Language.evalExpr, ``Protocol.Proves.claim, ``Session.induction] do
    if joint.contains name then throwError "joint correspondence uses {name}"
  let system <- collect ``Emitted.sourceGuarantee
  for name in [``Joint.combined_iff, ``Joint.Checked.project, ``Joint.reflectAccount,
      ``Resource.reflect, ``Gnosis.Verifier.Flow.PathWitness.extract,
      ``Gnosis.Libraries.Execution.Evidence.decode, ``Gnosis.Libraries.Execution.selected] do
    unless system.contains name do throwError "source guarantee bypasses {name}"
  logInfo "Checked independence of the local tables and reconstruction of both R paths."
