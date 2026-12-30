import Lean.Elab.Command
import Verifier.ApiTrace
import Verifier.EntryAgreement
import Verifier.ExpressionDepth
import Verifier.StreamWorkflow
import Verifier.StreamReplacement
import Verifier.StreamUnits
import Verifier.ScanWorkflow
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
#print axioms Gnosis.Verifier.Stream.Peeling.transfer
#print axioms Gnosis.Verifier.Stream.Peeling.scope
#print axioms Gnosis.Verifier.Stream.Peeling.transport
#print axioms Gnosis.Verifier.Stream.Copy.conditions.path
#print axioms Gnosis.Verifier.Stream.Copy.conditions.exact
#print axioms Gnosis.Verifier.Stream.Copy.conditions.allReturns
#print axioms Gnosis.Verifier.Stream.Copy.Copied.ofUniform
#print axioms Gnosis.Verifier.Stream.Copy.conditions.copy
#print axioms Gnosis.Verifier.Stream.Copy.conditions.copy_iff
#print axioms Gnosis.Verifier.Stream.Copy.conditions.finite
#print axioms Gnosis.Verifier.Stream.Copy.annotated.copy_iff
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
#print axioms Gnosis.Verifier.LocalEvidence.Supported.sound
#print axioms Gnosis.Verifier.Flow.Uniform.composition
#print axioms Gnosis.Verifier.Flow.Uniform.row_iff
#print axioms Gnosis.Verifier.Flow.Uniform.reflectAt
#print axioms Gnosis.Verifier.Flow.Uniform.exact
#print axioms Gnosis.Verifier.Flow.Uniform.tables
#print axioms Gnosis.Verifier.Flow.Uniform.expanded
#print axioms Gnosis.Verifier.Flow.Uniform.expandAt
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.inductWith
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.conservative
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.discharge
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.closure
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.inductionProof
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.entryProof
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.emptyLaw
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.stopLaw
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.emitLaw
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.faultLaw
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.joinLaw
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.Machine.localValidity
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.Machine.travelFromSession
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.laws
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.endpoints
#print axioms Gnosis.Verifier.Stream.Copy.Descriptor.laws
#print axioms Gnosis.Verifier.Stream.Copy.Descriptor.point_injective
#print axioms Gnosis.Verifier.Stream.Copy.Descriptor.exact
#print axioms Gnosis.Verifier.Stream.Copy.Descriptor.fromSession
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.Machine.boundaryValidity
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.travelFromSession
#print axioms Gnosis.Verifier.Stream.Copy.WriteInduction.straight
#print axioms Gnosis.Verifier.Stream.Copy.WriteInduction.inductionProof
#print axioms Gnosis.Verifier.Stream.Copy.WriteInduction.localValidity
#print axioms Gnosis.Verifier.Stream.Copy.WriteInduction.loopFromDrain
#print axioms Gnosis.Verifier.Stream.Copy.WriteInduction.grouping
#print axioms Gnosis.Verifier.Stream.Copy.WriteInduction.separated
#print axioms Gnosis.Verifier.Stream.Copy.WriteInduction.composeProof
#print axioms Gnosis.Verifier.Stream.Copy.WriteInduction.skipProof
#print axioms Gnosis.Verifier.Stream.Copy.WriteInduction.skipAt
#print axioms Gnosis.Verifier.Stream.Copy.emptyRead
#print axioms Gnosis.Verifier.Stream.Copy.WriteInduction.composeAt
#print axioms Gnosis.Verifier.Stream.Copy.WriteInduction.composed
#print axioms Gnosis.Verifier.Stream.Copy.ControlPlan.derive
#print axioms Gnosis.Verifier.Stream.Copy.ControlPlan.closure
#print axioms Gnosis.Verifier.Stream.Copy.ControlPlan.inductionProof
#print axioms Gnosis.Verifier.Stream.Copy.ControlPlan.localValidity
#print axioms Gnosis.Verifier.Stream.Copy.ControlPlan.reflectEffect
#print axioms Gnosis.Verifier.Stream.Copy.ControlPlan.run
#print axioms Gnosis.Verifier.Stream.Copy.Control.grouping
#print axioms Gnosis.Verifier.Stream.Copy.Control.key_inj
#print axioms Gnosis.Verifier.Stream.Copy.Control.more
#print axioms Gnosis.Verifier.Stream.Copy.Control.nextFile
#print axioms Gnosis.Verifier.Stream.Copy.Control.laws
#print axioms Gnosis.Verifier.Stream.Copy.Arithmetic.Term.calculates
#print axioms Gnosis.Verifier.Stream.Copy.WriteCertificate.Proof.supported
#print axioms Gnosis.Verifier.Stream.Copy.WriteCertificate.Proof.balance
#print axioms Gnosis.Verifier.Stream.Copy.WriteCertificate.Proof.laws
#print axioms Gnosis.Verifier.Stream.Copy.Strategy.reference
#print axioms Gnosis.Verifier.Stream.Copy.Control.bodyWith
#print axioms Gnosis.Verifier.Stream.Copy.Guards.alignment
#print axioms Gnosis.Verifier.Stream.Copy.Guards.discharge
#print axioms Gnosis.Verifier.Stream.Copy.Guards.certify
#print axioms Gnosis.Verifier.Stream.Copy.ControlEvidence.generated
#print axioms Gnosis.Verifier.Stream.Copy.conditions.combine
#print axioms Gnosis.Verifier.Stream.Copy.sendPrefix
#print axioms Gnosis.Verifier.Stream.Copy.sendStopped
#print axioms Gnosis.Verifier.Stream.Copy.fillChunk
#print axioms Gnosis.Verifier.Stream.Copy.Environment.Step.decreases
#print axioms Gnosis.Verifier.Stream.Copy.Environment.Run.finishes
#print axioms Gnosis.Verifier.Stream.Copy.Environment.Run.bound
#print axioms Gnosis.Verifier.Stream.Copy.Environment.available
#print axioms Gnosis.Verifier.Stream.Copy.Environment.extend
#print axioms Gnosis.Verifier.Stream.Copy.Environment.noInfiniteBoundedInput
#print axioms Gnosis.Verifier.Stream.Copy.Environment.Run.session
#print axioms Gnosis.Verifier.Stream.Copy.Environment.complete
#print axioms Gnosis.Verifier.Stream.Copy.Environment.exact
#print axioms Gnosis.Verifier.Stream.Copy.Environment.Run.observations
#print axioms Gnosis.Verifier.Stream.Copy.Environment.Run.balance
#print axioms Gnosis.Verifier.Stream.Copy.Environment.volume_eq
#print axioms Gnosis.Verifier.Stream.Copy.Environment.Step.access
#print axioms Gnosis.Verifier.Stream.Copy.Environment.Run.memory
#print axioms Gnosis.Verifier.Stream.Copy.Environment.Run.safe
#print axioms Gnosis.Verifier.Stream.Copy.Environment.Run.waiting
#print axioms Gnosis.Verifier.Stream.Copy.VerifiedContract.boundary
#print axioms Gnosis.Verifier.Stream.Copy.Emitted.environmentGuarantee
#print axioms Gnosis.Verifier.Stream.marked.erase
#print axioms Gnosis.Verifier.Stream.Peeling.transferMarked
#print axioms Gnosis.Verifier.Stream.ReplyPrefix.statements
#print axioms Gnosis.Verifier.Stream.ReplyPrefix.truncate
#print axioms Gnosis.Verifier.Flow.Obligations.attach_checked
#print axioms Gnosis.Verifier.Flow.Obligations.attach_lookup
#print axioms Gnosis.Verifier.Stream.Copy.Control.body
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Admitted.bodyByCases
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.combine
#print axioms Gnosis.Verifier.Stream.Copy.ResourcePlan.Part.reflect
#print axioms Gnosis.Verifier.Stream.Copy.Descriptor.endpoints
#print axioms Gnosis.Verifier.Stream.Copy.SessionEntry.proof
#print axioms Gnosis.Verifier.Stream.Copy.SessionEntry.localValidity
#print axioms Gnosis.Verifier.Stream.Copy.SessionEntry.run
#print axioms Gnosis.Verifier.Stream.Copy.SessionEntry.buffered
#print axioms Gnosis.Verifier.Stream.Copy.positiveRead
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Drains.iterates
#print axioms Gnosis.Verifier.Stream.Copy.UniformCopy.introduce
#print axioms Gnosis.Verifier.Stream.Copy.UniformCopy.project
#print axioms Gnosis.Verifier.Stream.Copy.UniformCopy.combined_iff
#print axioms Gnosis.Verifier.Stream.Copy.VerifiedContract.uniform_iff
#print axioms Gnosis.Verifier.Stream.Copy.ControlEvidence.execution
#print axioms Gnosis.Verifier.Stream.Copy.VerifiedContract.execution
#print axioms Gnosis.Verifier.Stream.Copy.Emitted.uniformAgreement
#print axioms Gnosis.Verifier.Flow.run_iff
#print axioms Gnosis.Verifier.Flow.Obligations.sound
#print axioms Gnosis.Verifier.Flow.Obligations.exactValid
#print axioms Gnosis.Verifier.Flow.Obligations.agreement
#print axioms Gnosis.Verifier.Flow.Obligations.complete
#print axioms Gnosis.Verifier.Flow.Obligations.sites_iff
#print axioms Gnosis.Verifier.Flow.Obligations.unique
#print axioms Gnosis.Verifier.Flow.Obligations.check_iff
#print axioms Gnosis.Verifier.Flow.Obligations.checked
#print axioms Gnosis.Verifier.Flow.Obligations.restrict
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
#print axioms Gnosis.Verifier.Stream.Copy.Interface.exported
#print axioms Gnosis.Verifier.Stream.Copy.Interface.covers
#print axioms Gnosis.Verifier.Stream.Copy.Interface.unique
#print axioms Gnosis.Verifier.Stream.Copy.Interface.Matches.same
#print axioms Gnosis.Verifier.Stream.Copy.Verified.provides
#print axioms Gnosis.Verifier.Stream.Copy.Verified.provider
#print axioms Gnosis.Verifier.Stream.Copy.Verified.replacement
#print axioms Gnosis.Verifier.Stream.Copy.Borrows.direct
#print axioms Gnosis.Verifier.Stream.Copy.Borrows.fill
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Admitted.memoryWith
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Admitted.bodyWithClient
#print axioms Gnosis.Verifier.Stream.Copy.Environment.Run.boundary
#print axioms Gnosis.Verifier.Stream.Copy.Writer.accounting
#print axioms Gnosis.Verifier.Stream.Copy.Writer.provider
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Effect.execution
#print axioms Gnosis.Compiler.genStmt_fill
#print axioms Gnosis.Compiler.genFunction_install
#print axioms Gnosis.Compiler.definitions_install
#print axioms Gnosis.Compiler.definitions_append
#print axioms Gnosis.Compiler.separate
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Units.guarantee
#print axioms Gnosis.Language.Linking.resolvedStmt
#print axioms Gnosis.Language.Linking.resolved
#print axioms Gnosis.Verifier.Stream.Scan.Spec.meaning
#print axioms Gnosis.Verifier.Stream.Scan.count_le
#print axioms Gnosis.Verifier.Stream.Scan.Spec.append
#print axioms Gnosis.Verifier.Stream.Scan.transition
#print axioms Gnosis.Verifier.Stream.Scan.Action.runs
#print axioms Gnosis.Verifier.Stream.Scan.iteration
#print axioms Gnosis.Verifier.Stream.Scan.loop_runs
#print axioms Gnosis.Verifier.Stream.Scan.Spec.noOverflow
#print axioms Gnosis.Verifier.Stream.Scan.chunk
#print axioms Gnosis.Verifier.Stream.Scan.reads
#print axioms Gnosis.Verifier.Stream.Scan.scan_correct
#print axioms Gnosis.Verifier.Stream.Scan.Reads.cover
#print axioms Gnosis.Verifier.Stream.Scan.supported
#print axioms Gnosis.Verifier.Stream.Scan.target
#print axioms Gnosis.Verifier.Stream.Scan.Verified.guarantee
#print axioms Gnosis.Verifier.Stream.Scan.Emitted.guarantee
#print axioms Gnosis.Compiler.Machine.dispatch
#print axioms Gnosis.Compiler.Machine.lookup
#print axioms Gnosis.Compiler.Machine.Plays.full
#print axioms Gnosis.Compiler.Machine.Trace.next
#print axioms Gnosis.Compiler.Machine.execute_mono
#print axioms Gnosis.Compiler.Machine.Below.fits
#print axioms Gnosis.Compiler.Machine.compareIR_ok
#print axioms Gnosis.Compiler.Machine.checked_ok
#print axioms Gnosis.Verifier.Stream.Lowering.unary_correct
#print axioms Gnosis.Verifier.Stream.Lowering.binary_correct
#print axioms Gnosis.Verifier.Stream.Lowering.Agree.load
#print axioms Gnosis.Verifier.Stream.Lowering.Agree.assign
#print axioms Gnosis.Verifier.Stream.Lowering.expressions
#print axioms Gnosis.Verifier.Stream.Lowering.statement
#print axioms Gnosis.Verifier.Stream.Lowering.execution
#print axioms Gnosis.Verifier.Stream.Copy.Copied.target
#print axioms Gnosis.Verifier.Stream.Copy.TargetContract.ofSource
#print axioms Gnosis.Verifier.Stream.Copy.Emitted.targetGuarantee
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Emission.targetGuarantee
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Units.targetGuarantee
#print axioms Gnosis.Compiler.Dispatch.lookup
#print axioms Gnosis.Compiler.Dispatch.genErase
#print axioms Gnosis.Compiler.Dispatch.genLower
#print axioms Gnosis.Compiler.Dispatch.definitionsLower
#print axioms Gnosis.Compiler.Dispatch.statement
#print axioms Gnosis.Compiler.Dispatch.execution
#print axioms Gnosis.Compiler.Dispatch.compilation
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Provider.correct
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Units.dispatch
#print axioms Gnosis.Language.Linking.lookup
#print axioms Gnosis.Verifier.Stream.nestedRun
#print axioms Gnosis.Verifier.Stream.nestedReflect
#print axioms Gnosis.Verifier.Stream.Stack.active_embed
#print axioms Gnosis.Verifier.Stream.Runs.invoke
#print axioms Gnosis.Verifier.Stream.Evaluates.invoke
#print axioms Gnosis.Verifier.Stream.Copy.Protocol.Admitted.bodyUsing
#print axioms Gnosis.Verifier.Stream.Copy.PositiveRead.reader
#print axioms Gnosis.Verifier.Stream.Copy.Witnesses.ofCopy
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.fill
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.positiveRead
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.reader
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Entry.link
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Entry.supported
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Entry.execution
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Entry.copy
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Entry.boundary
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Provider.service
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Provider.guarantee
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Caller.client
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.connect
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Linked.replacement
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Linked.replay
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Emission.sourceGuarantee
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Imported.Matches.same
#print axioms Gnosis.Verifier.Stream.Copy.Writer.read
#print axioms Gnosis.Verifier.Stream.Copy.Writer.borrows
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Link.path
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Link.copy
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Link.boundary
#print axioms Gnosis.Verifier.Stream.Copy.Writer.exportOf
#print axioms Gnosis.Verifier.Stream.Copy.Writer.reference
#print axioms Gnosis.Verifier.Stream.Copy.Writer.certified
#print axioms Gnosis.Verifier.Stream.Copy.Writer.split
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Export.replace
#print axioms Gnosis.Verifier.Stream.Copy.Writer.rejectDiscard
#print axioms Gnosis.Verifier.Stream.Copy.application_iff
#print axioms Gnosis.Verifier.Stream.Copy.Writer.transfer
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Standalone.supported
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Standalone.run
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Standalone.Checked.returns
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Standalone.Checked.guarantee
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Standalone.Returns.invoke_iff
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Standalone.inline_iff
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Standalone.Checked.inline
#print axioms Gnosis.Verifier.Stream.Copy.Checked.reuse
#print axioms Gnosis.Verifier.Stream.Copy.VerifiedContract.correct
#print axioms Gnosis.Verifier.Stream.Copy.Writer.client
#print axioms Gnosis.Verifier.Stream.Copy.Writer.connect
#print axioms Gnosis.Verifier.Stream.Copy.Writer.Relinked.replacement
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
      ``Gnosis.Verifier.Stream.Peeling.transfer,
      ``Gnosis.Verifier.Stream.Peeling.scope,
      ``Gnosis.Verifier.Stream.Peeling.transport,
      ``Gnosis.Verifier.Stream.Copy.conditions.path,
      ``Gnosis.Verifier.Stream.Copy.conditions.exact,
      ``Gnosis.Verifier.Stream.Copy.conditions.allReturns,
      ``Gnosis.Verifier.Stream.Copy.Copied.ofUniform,
      ``Gnosis.Verifier.Stream.Copy.conditions.copy,
      ``Gnosis.Verifier.Stream.Copy.conditions.copy_iff,
      ``Gnosis.Verifier.Stream.Copy.conditions.finite,
      ``Gnosis.Verifier.Stream.Copy.annotated.copy_iff,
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
      ``Gnosis.Verifier.LocalEvidence.Supported.sound,
      ``Gnosis.Verifier.Flow.Uniform.composition,
      ``Gnosis.Verifier.Flow.Uniform.row_iff,
      ``Gnosis.Verifier.Flow.Uniform.reflectAt,
      ``Gnosis.Verifier.Flow.Uniform.exact,
      ``Gnosis.Verifier.Flow.Uniform.tables,
      ``Gnosis.Verifier.Flow.Uniform.expanded,
      ``Gnosis.Verifier.Flow.Uniform.expandAt,
      ``Gnosis.Verifier.Stream.Copy.Protocol.inductWith,
      ``Gnosis.Verifier.Stream.Copy.Protocol.conservative,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.discharge,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.closure,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.inductionProof,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.entryProof,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.emptyLaw,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.stopLaw,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.emitLaw,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.faultLaw,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.joinLaw,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.Machine.localValidity,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.Machine.travelFromSession,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.laws,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.endpoints,
      ``Gnosis.Verifier.Stream.Copy.Descriptor.laws,
      ``Gnosis.Verifier.Stream.Copy.Descriptor.point_injective,
      ``Gnosis.Verifier.Stream.Copy.Descriptor.exact,
      ``Gnosis.Verifier.Stream.Copy.Descriptor.fromSession,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.Machine.boundaryValidity,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.travelFromSession,
      ``Gnosis.Verifier.Stream.Copy.WriteInduction.straight,
      ``Gnosis.Verifier.Stream.Copy.WriteInduction.inductionProof,
      ``Gnosis.Verifier.Stream.Copy.WriteInduction.localValidity,
      ``Gnosis.Verifier.Stream.Copy.WriteInduction.loopFromDrain,
      ``Gnosis.Verifier.Stream.Copy.WriteInduction.grouping,
      ``Gnosis.Verifier.Stream.Copy.WriteInduction.separated,
      ``Gnosis.Verifier.Stream.Copy.WriteInduction.composeProof,
      ``Gnosis.Verifier.Stream.Copy.WriteInduction.skipProof,
      ``Gnosis.Verifier.Stream.Copy.WriteInduction.skipAt,
      ``Gnosis.Verifier.Stream.Copy.emptyRead,
      ``Gnosis.Verifier.Stream.Copy.WriteInduction.composeAt,
      ``Gnosis.Verifier.Stream.Copy.WriteInduction.composed,
      ``Gnosis.Verifier.Stream.Copy.ControlPlan.derive,
      ``Gnosis.Verifier.Stream.Copy.ControlPlan.closure,
      ``Gnosis.Verifier.Stream.Copy.ControlPlan.inductionProof,
      ``Gnosis.Verifier.Stream.Copy.ControlPlan.localValidity,
      ``Gnosis.Verifier.Stream.Copy.ControlPlan.reflectEffect,
      ``Gnosis.Verifier.Stream.Copy.ControlPlan.run,
      ``Gnosis.Verifier.Stream.Copy.Control.grouping,
      ``Gnosis.Verifier.Stream.Copy.Control.key_inj,
      ``Gnosis.Verifier.Stream.Copy.Control.more,
      ``Gnosis.Verifier.Stream.Copy.Control.nextFile,
      ``Gnosis.Verifier.Stream.Copy.Control.laws,
      ``Gnosis.Verifier.Stream.Copy.Arithmetic.Term.calculates,
      ``Gnosis.Verifier.Stream.Copy.WriteCertificate.Proof.supported,
      ``Gnosis.Verifier.Stream.Copy.WriteCertificate.Proof.balance,
      ``Gnosis.Verifier.Stream.Copy.WriteCertificate.Proof.laws,
      ``Gnosis.Verifier.Stream.Copy.Strategy.reference,
      ``Gnosis.Verifier.Stream.Copy.Control.bodyWith,
      ``Gnosis.Verifier.Stream.Copy.Guards.alignment,
      ``Gnosis.Verifier.Stream.Copy.Guards.discharge,
      ``Gnosis.Verifier.Stream.Copy.Guards.certify,
      ``Gnosis.Verifier.Stream.Copy.ControlEvidence.generated,
      ``Gnosis.Verifier.Stream.Copy.conditions.combine,
      ``Gnosis.Verifier.Stream.Copy.sendPrefix,
      ``Gnosis.Verifier.Stream.Copy.sendStopped,
      ``Gnosis.Verifier.Stream.Copy.fillChunk,
      ``Gnosis.Verifier.Stream.Copy.Environment.Step.decreases,
      ``Gnosis.Verifier.Stream.Copy.Environment.Run.finishes,
      ``Gnosis.Verifier.Stream.Copy.Environment.Run.bound,
      ``Gnosis.Verifier.Stream.Copy.Environment.available,
      ``Gnosis.Verifier.Stream.Copy.Environment.extend,
      ``Gnosis.Verifier.Stream.Copy.Environment.noInfiniteBoundedInput,
      ``Gnosis.Verifier.Stream.Copy.Environment.Run.session,
      ``Gnosis.Verifier.Stream.Copy.Environment.complete,
      ``Gnosis.Verifier.Stream.Copy.Environment.exact,
      ``Gnosis.Verifier.Stream.Copy.Environment.Run.observations,
      ``Gnosis.Verifier.Stream.Copy.Environment.Run.balance,
      ``Gnosis.Verifier.Stream.Copy.Environment.volume_eq,
      ``Gnosis.Verifier.Stream.Copy.Environment.Step.access,
      ``Gnosis.Verifier.Stream.Copy.Environment.Run.memory,
      ``Gnosis.Verifier.Stream.Copy.Environment.Run.safe,
      ``Gnosis.Verifier.Stream.Copy.Environment.Run.waiting,
      ``Gnosis.Verifier.Stream.Copy.VerifiedContract.boundary,
      ``Gnosis.Verifier.Stream.Copy.Emitted.environmentGuarantee,
      ``Gnosis.Verifier.Stream.marked.erase,
      ``Gnosis.Verifier.Stream.Peeling.transferMarked,
      ``Gnosis.Verifier.Stream.ReplyPrefix.statements,
      ``Gnosis.Verifier.Stream.ReplyPrefix.truncate,
      ``Gnosis.Verifier.Flow.Obligations.attach_checked,
      ``Gnosis.Verifier.Flow.Obligations.attach_lookup,
      ``Gnosis.Verifier.Stream.Copy.Control.body,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Admitted.bodyByCases,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.combine,
      ``Gnosis.Verifier.Stream.Copy.ResourcePlan.Part.reflect,
      ``Gnosis.Verifier.Stream.Copy.Descriptor.endpoints,
      ``Gnosis.Verifier.Stream.Copy.SessionEntry.proof,
      ``Gnosis.Verifier.Stream.Copy.SessionEntry.localValidity,
      ``Gnosis.Verifier.Stream.Copy.SessionEntry.run,
      ``Gnosis.Verifier.Stream.Copy.SessionEntry.buffered,
      ``Gnosis.Verifier.Stream.Copy.positiveRead,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Drains.iterates,
      ``Gnosis.Verifier.Stream.Copy.UniformCopy.introduce,
      ``Gnosis.Verifier.Stream.Copy.UniformCopy.project,
      ``Gnosis.Verifier.Stream.Copy.UniformCopy.combined_iff,
      ``Gnosis.Verifier.Stream.Copy.VerifiedContract.uniform_iff,
      ``Gnosis.Verifier.Stream.Copy.ControlEvidence.execution,
      ``Gnosis.Verifier.Stream.Copy.VerifiedContract.execution,
      ``Gnosis.Verifier.Stream.Copy.Emitted.uniformAgreement,
      ``Gnosis.Verifier.Flow.run_iff,
      ``Gnosis.Verifier.Flow.Obligations.sound,
      ``Gnosis.Verifier.Flow.Obligations.exactValid,
      ``Gnosis.Verifier.Flow.Obligations.agreement,
      ``Gnosis.Verifier.Flow.Obligations.complete,
      ``Gnosis.Verifier.Flow.Obligations.sites_iff,
      ``Gnosis.Verifier.Flow.Obligations.unique,
      ``Gnosis.Verifier.Flow.Obligations.check_iff,
      ``Gnosis.Verifier.Flow.Obligations.checked,
      ``Gnosis.Verifier.Flow.Obligations.restrict,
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
      ``Gnosis.Verifier.Stream.Copy.Interface.exported,
      ``Gnosis.Verifier.Stream.Copy.Interface.covers,
      ``Gnosis.Verifier.Stream.Copy.Interface.unique,
      ``Gnosis.Verifier.Stream.Copy.Interface.Matches.same,
      ``Gnosis.Verifier.Stream.Copy.Verified.provides,
      ``Gnosis.Verifier.Stream.Copy.Verified.provider,
      ``Gnosis.Verifier.Stream.Copy.Verified.replacement,
      ``Gnosis.Verifier.Stream.Copy.Borrows.direct,
      ``Gnosis.Verifier.Stream.Copy.Borrows.fill,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Admitted.memoryWith,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Admitted.bodyWithClient,
      ``Gnosis.Verifier.Stream.Copy.Environment.Run.boundary,
      ``Gnosis.Verifier.Stream.Copy.Writer.accounting,
      ``Gnosis.Verifier.Stream.Copy.Writer.provider,
      ``Gnosis.Verifier.Stream.Copy.Writer.Effect.execution,
      ``Gnosis.Compiler.genStmt_fill,
      ``Gnosis.Compiler.genFunction_install,
      ``Gnosis.Compiler.definitions_install,
      ``Gnosis.Compiler.definitions_append,
      ``Gnosis.Compiler.separate,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Units.guarantee,
      ``Gnosis.Language.Linking.resolvedStmt,
      ``Gnosis.Language.Linking.resolved,
      ``Gnosis.Verifier.Stream.Scan.Spec.meaning,
      ``Gnosis.Verifier.Stream.Scan.count_le,
      ``Gnosis.Verifier.Stream.Scan.Spec.append,
      ``Gnosis.Verifier.Stream.Scan.transition,
      ``Gnosis.Verifier.Stream.Scan.Action.runs,
      ``Gnosis.Verifier.Stream.Scan.iteration,
      ``Gnosis.Verifier.Stream.Scan.loop_runs,
      ``Gnosis.Verifier.Stream.Scan.Spec.noOverflow,
      ``Gnosis.Verifier.Stream.Scan.chunk,
      ``Gnosis.Verifier.Stream.Scan.reads,
      ``Gnosis.Verifier.Stream.Scan.scan_correct,
      ``Gnosis.Verifier.Stream.Scan.Reads.cover,
      ``Gnosis.Verifier.Stream.Scan.supported,
      ``Gnosis.Verifier.Stream.Scan.target,
      ``Gnosis.Verifier.Stream.Scan.Verified.guarantee,
      ``Gnosis.Verifier.Stream.Scan.Emitted.guarantee,
      ``Gnosis.Compiler.Machine.dispatch,
      ``Gnosis.Compiler.Machine.lookup,
      ``Gnosis.Compiler.Machine.Plays.full,
      ``Gnosis.Compiler.Machine.Trace.next,
      ``Gnosis.Compiler.Machine.execute_mono,
      ``Gnosis.Compiler.Machine.Below.fits,
      ``Gnosis.Compiler.Machine.compareIR_ok,
      ``Gnosis.Compiler.Machine.checked_ok,
      ``Gnosis.Verifier.Stream.Lowering.unary_correct,
      ``Gnosis.Verifier.Stream.Lowering.binary_correct,
      ``Gnosis.Verifier.Stream.Lowering.Agree.load,
      ``Gnosis.Verifier.Stream.Lowering.Agree.assign,
      ``Gnosis.Verifier.Stream.Lowering.expressions,
      ``Gnosis.Verifier.Stream.Lowering.statement,
      ``Gnosis.Verifier.Stream.Lowering.execution,
      ``Gnosis.Verifier.Stream.Copy.Copied.target,
      ``Gnosis.Verifier.Stream.Copy.TargetContract.ofSource,
      ``Gnosis.Verifier.Stream.Copy.Emitted.targetGuarantee,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Emission.targetGuarantee,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Units.targetGuarantee,
      ``Gnosis.Compiler.Dispatch.lookup,
      ``Gnosis.Compiler.Dispatch.genErase,
      ``Gnosis.Compiler.Dispatch.genLower,
      ``Gnosis.Compiler.Dispatch.definitionsLower,
      ``Gnosis.Compiler.Dispatch.statement,
      ``Gnosis.Compiler.Dispatch.execution,
      ``Gnosis.Compiler.Dispatch.compilation,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Provider.correct,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Units.dispatch,
      ``Gnosis.Language.Linking.lookup,
      ``Gnosis.Verifier.Stream.nestedRun,
      ``Gnosis.Verifier.Stream.nestedReflect,
      ``Gnosis.Verifier.Stream.Stack.active_embed,
      ``Gnosis.Verifier.Stream.Runs.invoke,
      ``Gnosis.Verifier.Stream.Evaluates.invoke,
      ``Gnosis.Verifier.Stream.Copy.Protocol.Admitted.bodyUsing,
      ``Gnosis.Verifier.Stream.Copy.PositiveRead.reader,
      ``Gnosis.Verifier.Stream.Copy.Witnesses.ofCopy,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.fill,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.positiveRead,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.reader,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Entry.link,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Entry.supported,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Entry.execution,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Entry.copy,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Entry.boundary,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Provider.service,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Provider.guarantee,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Caller.client,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.connect,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Linked.replacement,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Linked.replay,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Emission.sourceGuarantee,
      ``Gnosis.Verifier.Stream.Copy.Writer.Imported.Matches.same,
      ``Gnosis.Verifier.Stream.Copy.Writer.read,
      ``Gnosis.Verifier.Stream.Copy.Writer.borrows,
      ``Gnosis.Verifier.Stream.Copy.Writer.Link.path,
      ``Gnosis.Verifier.Stream.Copy.Writer.Link.copy,
      ``Gnosis.Verifier.Stream.Copy.Writer.Link.boundary,
      ``Gnosis.Verifier.Stream.Copy.Writer.exportOf,
      ``Gnosis.Verifier.Stream.Copy.Writer.reference,
      ``Gnosis.Verifier.Stream.Copy.Writer.certified,
      ``Gnosis.Verifier.Stream.Copy.Writer.split,
      ``Gnosis.Verifier.Stream.Copy.Writer.Export.replace,
      ``Gnosis.Verifier.Stream.Copy.Writer.rejectDiscard,
      ``Gnosis.Verifier.Stream.Copy.application_iff,
      ``Gnosis.Verifier.Stream.Copy.Writer.transfer,
      ``Gnosis.Verifier.Stream.Copy.Writer.Standalone.supported,
      ``Gnosis.Verifier.Stream.Copy.Writer.Standalone.run,
      ``Gnosis.Verifier.Stream.Copy.Writer.Standalone.Checked.returns,
      ``Gnosis.Verifier.Stream.Copy.Writer.Standalone.Checked.guarantee,
      ``Gnosis.Verifier.Stream.Copy.Writer.Standalone.Returns.invoke_iff,
      ``Gnosis.Verifier.Stream.Copy.Writer.Standalone.inline_iff,
      ``Gnosis.Verifier.Stream.Copy.Writer.Standalone.Checked.inline,
      ``Gnosis.Verifier.Stream.Copy.Checked.reuse,
      ``Gnosis.Verifier.Stream.Copy.VerifiedContract.correct,
      ``Gnosis.Verifier.Stream.Copy.Writer.client,
      ``Gnosis.Verifier.Stream.Copy.Writer.connect,
      ``Gnosis.Verifier.Stream.Copy.Writer.Relinked.replacement,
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
  let rec recursiveStep : Expr -> Bool
    | .forallE _ d b _ => d.isAppOf ``Gnosis.Verifier.Stream.Step || recursiveStep b
    | _ => false
  for name in step.ctors do
    let some decl := env.find? name | throwError "missing step {name}"
    if [``Gnosis.Verifier.Stream.Step.leave, ``Gnosis.Verifier.Stream.Step.resume].contains name then
      continue
    if name == ``Gnosis.Verifier.Stream.Step.inside then
      unless recursiveStep decl.type do throwError "nested execution needs the inner step"
      continue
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

  for root in [``Joint.Local, ``Resource.Local, ``Gnosis.Libraries.Execution.Evidence.Valid,
      ``UniformCopy.rows, ``ResourcePlan.machine, ``Descriptor.machine,
      ``ResourcePlan.Machine.extras, ``WriteInduction.extras, ``ControlPlan.extras,
      ``Control.machine, ``Control.plans, ``SessionEntry.facts,
      ``Gnosis.Verifier.Flow.Uniform.Row] do
    let deps <- collect root
    for name in [``Gnosis.Verifier.Flow.Run, ``EntryPath, ``Path, ``MemorySteps, ``Safe,
        ``Session, ``Protocol.Admitted, ``Gnosis.Language.executeWithFuel] do
      if deps.contains name then throwError "local evidence {root} assumes {name}"
  for root in [``Gnosis.Verifier.Flow.Uniform.composition, ``Gnosis.Verifier.Flow.Uniform.expanded,
      ``ResourcePlan.entryProof, ``WriteInduction.inductionProof,
      ``WriteInduction.composeProof, ``WriteInduction.skipProof, ``ControlPlan.inductionProof,
      ``SessionEntry.proof] do
    let deps <- collect root
    for name in [``Logic.Reasoning.Higher.Forces, ``Logic.Reasoning.Higher.Derives.soundness,
        ``Session, ``Protocol.Valid, ``Gnosis.Verifier.Flow.Run,
        ``Gnosis.Libraries.Execution.Evidence.Table] do
      if deps.contains name then throwError "R derivation {root} depends on {name}"
    for axiomName in (<- Lean.collectAxioms root).toList do
      unless [``propext, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in R derivation {root}"
  for root in [``ResourcePlan.Machine.localValidity, ``ResourcePlan.Machine.boundaryValidity,
      ``ResourcePlan.laws, ``ResourcePlan.endpoints, ``Descriptor.laws,
      ``WriteInduction.localValidity, ``ControlPlan.localValidity, ``Control.laws,
      ``WriteCertificate.Proof.laws, ``Guards.discharge,
      ``SessionEntry.localValidity] do
    let deps <- collect root
    for name in [``Protocol.Admitted, ``Protocol.Drains, ``Protocol.Reading,
        ``Protocol.Single, ``Protocol.Sequence, ``Protocol.Proves, ``Resource.Travel, ``EntryPath,
        ``Session, ``Safe, ``MemorySteps, ``Gnosis.Language.executeWithFuel,
        ``Gnosis.Language.evalStmt, ``Gnosis.Language.evalExpr] do
      if deps.contains name then throwError "uniform premise {root} assumes {name}"
  for root in [``ResourcePlan.travelFromSession, ``Descriptor.fromSession,
      ``WriteInduction.loopFromDrain, ``WriteInduction.composed,
      ``Control.body, ``SessionEntry.buffered] do
    let deps <- collect root
    unless deps.contains ``Protocol.inductionProof do
      throwError "{root} bypasses session induction in R"
    for name in [``Protocol.drainInduction, ``Protocol.readInduction, ``Protocol.inputCases,
        ``Protocol.inputsInduction, ``Protocol.sessionCases, ``Session.induction,
        ``Protocol.Proves.claim, ``Protocol.Supported.reflect,
        ``Gnosis.Libraries.Execution.Evidence.Table] do
      if deps.contains name then throwError "uniform proof {root} uses {name}"
  let reference <- collect ``Protocol.Admitted.bodyByCases
  for name in [``WriteInduction.inductionProof, ``WriteInduction.localValidity, ``WriteInduction.composeProof,
      ``WriteInduction.composed, ``WriteInduction.skipProof] do
    unless reference.contains name do throwError "read-body comparison bypasses {name}"
  for root in [``Gnosis.Verifier.Flow.Obligations.goal, ``Gnosis.Verifier.Flow.Obligations.valid,
      ``Gnosis.Verifier.Flow.Obligations.exactRanks, ``Gnosis.Verifier.Flow.Obligations.check,
      ``conditions, ``annotated, ``Gnosis.Verifier.Stream.Peeling.fold] do
    let deps <- collect root
    for name in [``Gnosis.Verifier.Flow.Run, ``EntryPath, ``Protocol.Admitted, ``Session,
        ``Gnosis.Language.executeWithFuel, ``Gnosis.Language.evalExpr, ``Gnosis.Language.evalStmt] do
      if deps.contains name then throwError "generated obligations {root} rely on {name}"
  for root in [``Environment.Step, ``Environment.Run, ``Environment.Complete,
      ``Environment.extend, ``Environment.Run.bound, ``Environment.Run.finishes,
      ``Environment.noInfiniteBoundedInput,
      ``Environment.Run.balance, ``Environment.Run.memory] do
    let deps <- collect root
    for name in [``Session, ``Drain, ``Reads, ``Inputs, ``Protocol.Admitted, ``EntryPath,
        ``Gnosis.Language.executeWithFuel, ``Gnosis.Language.evalStmt] do
      if deps.contains name then throwError "environment theorem {root} depends on {name}"
  for root in [``Interface.resolve, ``Interface.render, ``Interface.compareReview] do
    let deps <- collect root
    for name in [``Gnosis.Language.Source.parseProgram, ``parseProofs, ``Gnosis.Language.checkProgram,
        ``verify, ``Gnosis.Language.executeWithFuel] do
      if deps.contains name then throwError "interface resolution {root} depends on {name}"
  let caller <- collect ``Writer.Link.copy
  for name in [``Writer.read, ``Writer.borrows, ``Protocol.Admitted.bodyWithClient,
      ``Protocol.Admitted.memoryWith, ``Borrows.fill, ``Buffered.finish,
      ``UniformCopy.introduce, ``Copied.ofUniform] do
    unless caller.contains name do throwError "caller bypasses {name}"
  for name in [``Writer.provider, ``Writer.certified, ``Strategy, ``Control.laws,
      ``WriteInduction.composed, ``referenceRead, ``Protocol.Drains.path,
      ``Borrows.direct, ``SessionEntry.buffered, ``Protocol.Admitted.body] do
    if caller.contains name then throwError "caller relies on a concrete writer via {name}"
  let writer <- collect ``Writer.provider
  for name in [``Protocol.drainInduction, ``Protocol.Drains.path, ``authorize] do
    unless writer.contains name do throwError "writer bypasses {name}"
  for name in [``Writer.Link, ``mainWith, ``Session, ``Protocol.Admitted, ``EntryPath,
      ``Control.laws, ``SessionEntry.buffered, ``Gnosis.Language.executeWithFuel] do
    if writer.contains name then throwError "writer relies on a caller via {name}"
  let fn <- collect ``Writer.Standalone.Checked.guarantee
  for name in [``application_iff, ``Writer.Standalone.run, ``Protocol.Drains.path,
      ``WriteCertificate.Proof.success, ``WriteCertificate.Proof.submit,
      ``Gnosis.Verifier.Stream.Fragment.complete, ``Gnosis.Verifier.Stream.Runs.sound] do
    unless fn.contains name do throwError "standalone guarantee bypasses {name}"
  for name in [``Writer.Link, ``Writer.provider, ``mainWith, ``Protocol.Admitted,
      ``SessionEntry.buffered, ``EntryPath] do
    if fn.contains name then throwError "standalone writer relies on {name}"
  let reuse <- collect ``Writer.relink
  for name in [``Writer.connect, ``Writer.Link.boundary, ``Writer.Link.path,
      ``Gnosis.Language.Source.parseProgram, ``Gnosis.Language.checkProgram] do
    unless reuse.contains name do throwError "replacement bypasses {name}"
  for name in [``parseProofs, ``parseSpecifications, ``Gnosis.Verifier.Stream.parseBindings,
      ``Writer.provider, ``Writer.Standalone.check, ``verify, ``Interface.verify, ``checkFact] do
    if reuse.contains name then throwError "replacement rechecks a supplied premise via {name}"
  let imported <- collect ``Writer.Imported.Entry.copy
  for name in [``Writer.Imported.reader, ``Gnosis.Verifier.Stream.Runs.invoke,
      ``Writer.Imported.Service.effect, ``Protocol.Admitted.bodyUsing, ``Protocol.Admitted.memoryWith,
      ``UniformCopy.introduce, ``Copied.ofUniform] do
    unless imported.contains name do throwError "linked caller bypasses {name}"
  for name in [``Writer.Standalone.run, ``Writer.provider, ``Writer.certified,
      ``referenceRead, ``Protocol.Drains.path, ``Borrows.direct, ``Control.laws] do
    if imported.contains name then throwError "linked caller depends on a concrete writer via {name}"
  let service <- collect ``Writer.Imported.Provider.service
  for name in [``Writer.Standalone.run, ``Writer.accounting, ``Protocol.Drains.path,
      ``Writer.Imported.Provider.before, ``Writer.Imported.Provider.after] do
    unless service.contains name do throwError "imported service bypasses {name}"
  for name in [``Writer.Imported.Entry, ``Writer.Imported.Caller, ``mainUsing, ``Protocol.Admitted] do
    if service.contains name then throwError "provider depends on caller via {name}"
  let importedLink <- collect ``Writer.Imported.link
  for name in [``Writer.Imported.connect, ``Writer.Imported.Provider.service,
      ``Gnosis.Language.Linking.lookup, ``Gnosis.Language.checkProgram,
      ``Writer.Imported.Entry.boundary, ``Writer.Imported.Entry.copy] do
    unless importedLink.contains name do throwError "imported link bypasses {name}"
  for name in [``Writer.Imported.checkCaller, ``Writer.Imported.provide,
      ``Writer.Standalone.checkEvidence, ``checkLemmas, ``checkFact, ``checkPost, ``verify] do
    if importedLink.contains name then throwError "imported link reruns checks via {name}"
  let openClient <- collect ``Writer.Imported.checkCaller
  for name in [``Writer.Imported.provide, ``Writer.Imported.Provider.service,
      ``Writer.Standalone.run, ``Writer.Standalone.checkEvidence] do
    if openClient.contains name then throwError "open caller relies on a provider via {name}"
  let units <- collect ``Writer.Imported.checkUnits
  for name in [``Gnosis.Compiler.separate, ``Gnosis.Compiler.genStmt_fill,
      ``Gnosis.Compiler.genFunction_install, ``Writer.Imported.emitCaller, ``Writer.Imported.emitWriter] do
    unless units.contains name do throwError "separate emission bypasses {name}"
  let generate <- collect ``Writer.Imported.emitCaller
  for name in [``Writer.Imported.Provider, ``Writer.Imported.checkCaller, ``Writer.Imported.provide,
      ``parseProofs, ``Gnosis.Language.Linking.link] do
    if generate.contains name then throwError "independent caller generation relies on {name}"
  let lowered <- collect ``Writer.Imported.Units.dispatch
  for name in [``Gnosis.Compiler.Dispatch.execution, ``Gnosis.Compiler.Dispatch.statement,
      ``Gnosis.Language.Linking.resolved, ``Gnosis.Compiler.Dispatch.definitionsLower,
      ``Writer.Imported.Emission.sourceGuarantee] do
    unless lowered.contains name do throwError "dispatch bridge bypasses {name}"
  let evaluation <- collect ``Gnosis.Compiler.Dispatch.executeWithFuel
  for name in [``Gnosis.Language.evalStmt, ``Gnosis.Language.executeWithFuel,
      ``Gnosis.Language.Linking.fill, ``Gnosis.Compiler.Dispatch.lower] do
    if evaluation.contains name then throwError "target uses source execution via {name}"
  logInfo "Checked caller, writer and symbol dispatch dependency separation."
  let scan <- collect ``Gnosis.Verifier.Stream.Scan.Emitted.guarantee
  for name in [``Gnosis.Verifier.Stream.Scan.Verified.guarantee, ``Gnosis.Verifier.Stream.Scan.reads,
      ``Gnosis.Verifier.Stream.Scan.transition, ``Gnosis.Verifier.Stream.Scan.Action.runs,
      ``Gnosis.Verifier.Stream.Scan.Spec.noOverflow, ``Gnosis.Verifier.Stream.Scan.target,
      ``Gnosis.Verifier.Stream.Lowering.statement, ``Gnosis.Verifier.Stream.Runs.sound] do
    unless scan.contains name do throwError "scan build bypasses {name}"
  let scanner <- collect ``Gnosis.Verifier.Stream.Scan.reads
  for name in [``Gnosis.Language.evalStmt, ``Gnosis.Language.evalExpr, ``Gnosis.Compiler.Machine.execute,
      ``Gnosis.Verifier.Stream.Copy.Copied] do
    if scanner.contains name then throwError "scan path depends on {name}"
  logInfo "Checked independent scan path, byte counts, evaluator and target transfer."
  let machine <- collect ``Gnosis.Compiler.Machine.execute
  for name in [``Gnosis.Language.evalStmt, ``Gnosis.Language.evalExpr, ``Gnosis.Language.evalUnary,
      ``Gnosis.Language.evalBinary, ``Gnosis.Language.executeWithFuel, ``Gnosis.Language.receive,
      ``Gnosis.Compiler.Dispatch.evalStmt, ``Gnosis.Compiler.Machine.lower] do
    if machine.contains name then throwError "slot target uses source via {name}"
  let printer <- collect ``Gnosis.Compiler.Machine.render
  for name in [``Gnosis.Compiler.genExpr, ``Gnosis.Compiler.genStmt,
      ``Gnosis.Compiler.genFunction, ``Gnosis.Compiler.compileProgram] do
    if printer.contains name then throwError "slot printer uses source generation via {name}"
  for root in [``Emitted.targetGuarantee, ``Writer.Imported.Emission.targetGuarantee,
      ``Writer.Imported.Units.targetGuarantee] do
    let proof <- collect root
    for name in [``Gnosis.Verifier.Stream.Lowering.execution, ``Gnosis.Verifier.Stream.Lowering.statement,
        ``Gnosis.Verifier.Stream.Lowering.expressions, ``Gnosis.Compiler.Machine.execute_mono,
        ``Gnosis.Compiler.Machine.Trace.next, ``Gnosis.Compiler.Machine.render, ``Copied.target,
        ``TargetContract.ofSource, ``Environment.Run.session, ``Gnosis.Language.Linking.resolved] do
      unless proof.contains name do throwError "{root} bypasses {name}"
  logInfo "Checked word execution, slot printer and source proof dependencies."
  let boundary <- collect ``Emitted.environmentGuarantee
  for name in [``Environment.Run.session, ``Environment.complete, ``Environment.Run.memory,
      ``Environment.Run.bound, ``Environment.Run.finishes, ``Environment.Run.balance,
       ``Gnosis.Verifier.Stream.ReplyPrefix.truncate,
      ``VerifiedContract.copyFromProof] do
    unless boundary.contains name do throwError "environment guarantee bypasses {name}"
  logInfo "Checked independent environment steps, memory and interpreter prefix guarantees."
  let combined <- collect ``SessionEntry.buffered
  for name in [``Protocol.Admitted.bodyByCases, ``Protocol.Admitted.body,
      ``Protocol.Admitted.descriptors, ``ResourcePlan.travelFromSession, ``Descriptor.fromSession,
      ``Gnosis.Language.executeWithFuel, ``Gnosis.Language.evalStmt, ``Gnosis.Language.evalExpr] do
    if combined.contains name then throwError "universal entry relies on a separate path via {name}"
  logInfo "Checked the independent local premises and the universal R entry proof."
  let joint <- collect ``Joint.combined_iff
  for name in [``Gnosis.Language.executeWithFuel, ``Gnosis.Language.evalStmt,
      ``Gnosis.Language.evalExpr, ``Protocol.Proves.claim, ``Session.induction] do
    if joint.contains name then throwError "joint correspondence uses {name}"
  let system <- collect ``Emitted.sourceGuarantee
  for name in [``ResourcePlan.entryProof, ``ResourcePlan.Machine.localValidity,
      ``ResourcePlan.Machine.boundaryValidity, ``Descriptor.endpoints, ``Descriptor.exact,
      ``ControlPlan.inductionProof, ``ControlPlan.localValidity, ``ControlPlan.reflectEffect,
      ``Gnosis.Verifier.Stream.Peeling.transfer, ``Gnosis.Verifier.Flow.Obligations.sound,
      ``Control.laws, ``Control.grouping, ``Guards.alignment, ``Guards.discharge, ``Guards.certify,
      ``conditions.combine, ``ResourcePlan.combine, ``ResourcePlan.Part.reflect,
      ``SessionEntry.proof, ``SessionEntry.localValidity, ``SessionEntry.run, ``SessionEntry.buffered,
      ``UniformCopy.combined_iff, ``UniformCopy.project, ``Gnosis.Verifier.Flow.Uniform.reflectAt,
      ``Joint.combined_iff, ``Joint.Checked.project, ``Joint.reflectAccount,
      ``Resource.reflect, ``Gnosis.Verifier.Flow.PathWitness.extract,
      ``Gnosis.Libraries.Execution.Evidence.decode, ``Gnosis.Libraries.Execution.selected] do
    unless system.contains name do throwError "source guarantee bypasses {name}"
  logInfo "Checked independence of the local tables and reconstruction of both R paths."
