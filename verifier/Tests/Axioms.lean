import Verifier.DriverReplacement
import Verifier.ReaderReplacement
import Verifier.ReaderExport
import Verifier.LoopService
import Verifier.LoopDevice
import Verifier.FileDevice
import Verifier.FileReplacement
import Verifier.FileExport
import Verifier.HeapBuild
import Verifier.SharedContext
import Verifier.RegistryBytes
import Verifier.RegistryLifetime
import Verifier.PhysicalWitness
import Compiler.IntegerModel
import Verifier.Effects
import Verifier.Physical
import Verifier.ApiProduct
import Verifier.Release
import Verifier.ServiceContext
import Verifier.ServiceInclusion
import Compiler.IRAgreement
import Compiler.NamedSafety
import Verifier.CommandArguments
import Verifier.NamedTarget
import Compiler.ScalarFrame
import Verifier.CommandWorkflow
import Verifier.ExecutionWorkflow
import Lean.Elab.Command
import Verifier.ApiTrace
import Verifier.BufferEffects
import Verifier.ScanObservation
import Verifier.CopyCleanup
import Verifier.EntryAgreement
import Verifier.EntrySafety
import Verifier.PrefixEvidence
import Verifier.RequestContract
import Verifier.RequestReplay
import Verifier.ControlSafety
import Verifier.BufferTarget
import Verifier.ExpressionDepth
import Verifier.StreamWorkflow
import Verifier.StreamReplacement
import Verifier.StreamUnits
import Verifier.ScanWorkflow
import Verifier.CliScan
import Verifier.CliCopy
import Verifier.OptionLookup
import Verifier.SelectorTrace
import Verifier.SelectorUniversal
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
#print axioms Gnosis.Verifier.Stream.Statement.accept_iff
#print axioms Gnosis.Verifier.Stream.Statement.unary_iff
#print axioms Gnosis.Verifier.Stream.Statement.binary_iff
#print axioms Gnosis.Verifier.Stream.Statement.Agreement.paths
#print axioms Gnosis.Verifier.Stream.Statement.Agreement.exact
#print axioms Gnosis.Verifier.Stream.Statement.Agreement.eventual
#print axioms Gnosis.Verifier.Stream.Statement.Buffers.agreement
#print axioms Gnosis.Verifier.Stream.Statement.Buffers.owned
#print axioms Gnosis.Verifier.Stream.Statement.Buffers.fresh
#print axioms Gnosis.Verifier.Stream.Statement.Buffers.changes
#print axioms Gnosis.Verifier.Stream.Statement.Buffers.noReuse
#print axioms Gnosis.Verifier.Stream.Statement.Buffers.noDoubleFree
#print axioms Gnosis.Verifier.Stream.Statement.Buffers.exact
#print axioms Gnosis.Verifier.Stream.Statement.IO.agreement
#print axioms Gnosis.Verifier.Stream.Statement.IO.path
#print axioms Gnosis.Verifier.Stream.Statement.IO.Step.replace
#print axioms Gnosis.Verifier.Stream.Statement.IO.Step.frame
#print axioms Gnosis.Verifier.Stream.Statement.IO.owned
#print axioms Gnosis.Verifier.Stream.Statement.IO.exact
#print axioms Gnosis.Verifier.Stream.Statement.IO.afterRead
#print axioms Gnosis.Verifier.Stream.Statement.IO.sameView
#print axioms Gnosis.Verifier.Stream.Statement.IO.noStaleByte
#print axioms Gnosis.Verifier.Stream.Statement.IO.noStaleWrite
#print axioms Gnosis.Verifier.Stream.Statement.IO.noAccessAfterFree
#print axioms Gnosis.Verifier.Stream.Statement.IO.historyAt
#print axioms Gnosis.Verifier.Stream.Statement.IO.validByte
#print axioms Gnosis.Verifier.Stream.Statement.IO.validWrite
#print axioms Gnosis.Verifier.Stream.Statement.IO.noByteAfterFree
#print axioms Gnosis.Verifier.Stream.Statement.IO.Ready.fill
#print axioms Gnosis.Verifier.Stream.Scan.Reads.coverCanonical
#print axioms Gnosis.Verifier.Stream.Scan.Reads.replay
#print axioms Gnosis.Verifier.Stream.Scan.Verified.transfers
#print axioms Gnosis.Verifier.Stream.Copy.Buffer.agreement
#print axioms Gnosis.Verifier.Stream.Copy.Buffer.exact
#print axioms Gnosis.Verifier.Stream.Copy.Buffer.replay
#print axioms Gnosis.Verifier.Stream.Copy.Copied.transfers
#print axioms Gnosis.Verifier.Stream.Copy.VerifiedContract.transfers
#print axioms Gnosis.Verifier.Stream.Copy.VerifiedContract.stdinTransfers
#print axioms Gnosis.Verifier.Stream.Copy.VerifiedContract.fileTransfers
#print axioms Gnosis.Verifier.CliCopy.Checked.transfers
#print axioms Gnosis.Verifier.Stream.Copy.Buffer.preserves
#print axioms Gnosis.Verifier.Stream.Copy.Buffer.success
#print axioms Gnosis.Verifier.Stream.Scan.Reads.observed
#print axioms Gnosis.Verifier.Stream.Scan.Reads.reflect
#print axioms Gnosis.Verifier.Stream.Copy.Buffer.possible
#print axioms Gnosis.Verifier.Stream.Scan.Reads.possible
#print axioms Gnosis.Verifier.Stream.Copy.Buffer.pathLayout
#print axioms Gnosis.Verifier.Stream.Copy.Buffer.released
#print axioms Gnosis.Verifier.Stream.Copy.Buffer.guarantee
#print axioms Gnosis.Verifier.Stream.Statement.Argv.value_int
#print axioms Gnosis.Verifier.Stream.Statement.Argv.value_present
#print axioms Gnosis.Verifier.Stream.Statement.Argv.valid
#print axioms Gnosis.Verifier.Stream.Statement.Argv.missing
#print axioms Gnosis.Verifier.Stream.Statement.Argv.agreement
#print axioms Gnosis.Verifier.Stream.Statement.Argv.allowed
#print axioms Gnosis.Verifier.Stream.Statement.Argv.exact
#print axioms Gnosis.Verifier.Stream.Statement.Argv.consumed
#print axioms Gnosis.Verifier.Stream.Statement.Argv.eventual
#print axioms Gnosis.Verifier.Stream.Statement.Argv.probes_checked
#print axioms Gnosis.Verifier.Stream.Statement.Argv.observed
#print axioms Gnosis.Verifier.Stream.Statement.Argv.branch
#print axioms Gnosis.Verifier.Stream.Statement.Argv.matchRuns
#print axioms Gnosis.Verifier.Stream.Statement.Argv.compare
#print axioms Gnosis.Verifier.Cli.launch_at
#print axioms Gnosis.Verifier.Cli.launch_iff
#print axioms Gnosis.Verifier.Cli.shifted
#print axioms Gnosis.Verifier.Cli.selectSuffix
#print axioms Gnosis.Verifier.Cli.Invocation.handoff
#print axioms Gnosis.Verifier.Cli.Verified.handoff
#print axioms Gnosis.Verifier.Cli.Selector.accepts_iff
#print axioms Gnosis.Verifier.Cli.Lookup.ready_iff
#print axioms Gnosis.Verifier.Cli.Lookup.specialized
#print axioms Gnosis.Verifier.Cli.Lookup.first
#print axioms Gnosis.Verifier.Cli.Lookup.longTest
#print axioms Gnosis.Verifier.Cli.Lookup.longLookup
#print axioms Gnosis.Verifier.Cli.Lookup.longRun
#print axioms Gnosis.Verifier.Cli.Lookup.shortTest
#print axioms Gnosis.Verifier.Cli.Lookup.shortLookup
#print axioms Gnosis.Verifier.Cli.Lookup.longClassify
#print axioms Gnosis.Verifier.Cli.Lookup.route_spec
#print axioms Gnosis.Verifier.Cli.Lookup.cluster
#print axioms Gnosis.Verifier.Cli.Lookup.shortClassify
#print axioms Gnosis.Verifier.Cli.Lookup.codes
#print axioms Gnosis.Verifier.Cli.Selector.Evidence.checked
#print axioms Gnosis.Verifier.Cli.Selector.Evidence.handoff
#print axioms Gnosis.Verifier.Cli.Selector.SourceRun.execution
#print axioms Gnosis.Verifier.Cli.Selector.Evidence.targets
#print axioms Gnosis.Verifier.Cli.Selector.determined
#print axioms Gnosis.Verifier.Cli.Selector.Evidence.unique
#print axioms Gnosis.Verifier.Cli.Selector.check
#print axioms Gnosis.Verifier.Cli.Selector.certify
#print axioms Gnosis.Verifier.CliCopy.Checked.invocation
#print axioms Gnosis.Verifier.Cli.Selector.afterStop
#print axioms Gnosis.Verifier.Cli.Selector.stopIndex
#print axioms Gnosis.Verifier.Cli.Selector.sameReads
#print axioms Gnosis.Verifier.Cli.Selector.SourceRun.changeArguments
#print axioms Gnosis.Verifier.Cli.Selector.replace
#print axioms Gnosis.Verifier.CliCopy.Invocation.replace
#print axioms Gnosis.Verifier.CliCopy.Invocation.allOperands
#print axioms Gnosis.Verifier.CliCopy.Invocation.generalize
#print axioms Gnosis.Verifier.Stream.Copy.Session.openOrder
#print axioms Gnosis.Verifier.Stream.Copy.Session.operands
#print axioms Gnosis.Verifier.Stream.Statement.callFrame_values
#print axioms Gnosis.Verifier.Stream.Statement.invokeAt
#print axioms Gnosis.Verifier.Stream.Lowering.supportedStatement
#print axioms Gnosis.Verifier.Stream.Lowering.supportedExecution
#print axioms Gnosis.Verifier.Stream.Copy.TargetRun.ofExecution
#print axioms Gnosis.Verifier.Cli.Driver.agreement
#print axioms Gnosis.Verifier.Cli.Driver.permits_iff
#print axioms Gnosis.Verifier.Cli.Driver.safe
#print axioms Gnosis.Verifier.Cli.Driver.selection
#print axioms Gnosis.Verifier.Cli.Driver.selection_iff
#print axioms Gnosis.Verifier.Cli.Driver.rejection
#print axioms Gnosis.Verifier.Cli.Driver.check
#print axioms Gnosis.Verifier.Cli.Driver.Linked.execution
#print axioms Gnosis.Verifier.CliCopy.Checked.throughMain
#print axioms Gnosis.Verifier.CliCopy.Checked.operands
#print axioms Gnosis.Verifier.Stream.Statement.read
#print axioms Gnosis.Verifier.Stream.Statement.write
#print axioms Gnosis.Verifier.Stream.Statement.decodeExpr
#print axioms Gnosis.Verifier.Stream.Statement.encodeExpr
#print axioms Gnosis.Verifier.Stream.Statement.sound
#print axioms Gnosis.Verifier.Stream.Statement.complete
#print axioms Gnosis.Verifier.Stream.Statement.exact
#print axioms Gnosis.Verifier.Stream.Statement.fuel
#print axioms Gnosis.Verifier.Stream.Statement.bounded
#print axioms Gnosis.Verifier.Stream.Statement.atFuel
#print axioms Gnosis.Verifier.Stream.Statement.eventual
#print axioms Gnosis.Verifier.Stream.Statement.unique
#print axioms Gnosis.Verifier.Stream.Statement.failure
#print axioms Gnosis.Verifier.Stream.Statement.entry_iff
#print axioms Gnosis.Verifier.Stream.Fragment.supported
#print axioms Gnosis.Verifier.Stream.Runs.statement
#print axioms Gnosis.Verifier.Stream.Copy.SupportedEntry.returns
#print axioms Gnosis.Verifier.Stream.Copy.Emitted.statementAgreement
#print axioms Gnosis.Verifier.CliCopy.Checked.controller
#print axioms Gnosis.Verifier.Stream.Statement.expression_iff
#print axioms Gnosis.Verifier.Stream.Statement.arguments_iff
#print axioms Gnosis.Verifier.Stream.Statement.accepts_iff
#print axioms Gnosis.Verifier.Stream.Statement.covers_iff
#print axioms Gnosis.Verifier.Stream.Statement.coveredEntry
#print axioms Gnosis.Verifier.Stream.Scan.Verified.correspondence
#print axioms Gnosis.Verifier.CliCopy.Checked.correspondence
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
#print axioms Gnosis.Language.Cli.installed
#print axioms Gnosis.Verifier.Cli.replay_sound
#print axioms Gnosis.Verifier.Cli.Verified.case_ok
#print axioms Gnosis.Verifier.Cli.Verified.guarantee
#print axioms Gnosis.Verifier.Cli.Verified.allReturns
#print axioms Gnosis.Verifier.Cli.Parsed.complete
#print axioms Gnosis.Verifier.Cli.sound
#print axioms Gnosis.Verifier.Cli.Parsed.accounting
#print axioms Gnosis.Verifier.Cli.known_classification
#print axioms Gnosis.Verifier.Cli.Parsed.declared
#print axioms Gnosis.Verifier.Cli.Verified.policy_eq
#print axioms Gnosis.Verifier.Cli.Verified.parse_iff
#print axioms Gnosis.Verifier.Cli.Verified.accounting
#print axioms Gnosis.Verifier.Stream.EntryCase.realize
#print axioms Gnosis.Verifier.Stream.EntryCase.Checked.required
#print axioms Gnosis.Prover.Reasoning.interpretation
#print axioms Gnosis.Prover.Reasoning.Ground.discharge
#print axioms Gnosis.Prover.Reasoning.Ground.Certified.sound
#print axioms Gnosis.Prover.Reasoning.Ground.projectAtoms
#print axioms Gnosis.Prover.Reasoning.Ground.checkPair
#print axioms Gnosis.Prover.Reasoning.Ground.Certified.paired
#print axioms Gnosis.Prover.Reasoning.Ground.positive_witness
#print axioms Gnosis.Prover.Reasoning.Ground.Certified.witness
#print axioms Gnosis.Verifier.Stream.EntryCase.Realized.prefixes
#print axioms Gnosis.Verifier.Stream.EntryCase.Inputs.matches_sample
#print axioms Gnosis.Verifier.Stream.EntryCase.Inputs.agree
#print axioms Gnosis.Verifier.Stream.EntryCase.Inputs.valid
#print axioms Gnosis.Verifier.Stream.EntryCase.Checked.conclusions
#print axioms Gnosis.Verifier.Stream.EntryCase.exactScript
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Result.append
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Result.exact
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Result.word
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.counter_val
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.balance
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.pathBalance
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Balance.add
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.totals_append
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.shift
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.zero
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.checkWord
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Preserves.thenStep
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.transition
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.clean
#print axioms Gnosis.Verifier.Stream.Helpers.liveRelease
#print axioms Gnosis.Verifier.Stream.Helpers.releaseEffect
#print axioms Gnosis.Verifier.Stream.Helpers.Frame.nil
#print axioms Gnosis.Verifier.Stream.Helpers.Frame.drop
#print axioms Gnosis.Verifier.Stream.Helpers.Frame.sequence
#print axioms Gnosis.Verifier.Stream.Helpers.projection
#print axioms Gnosis.Verifier.Stream.Helpers.events_calls
#print axioms Gnosis.Verifier.Stream.Helpers.coverage
#print axioms Gnosis.Verifier.Stream.Helpers.output
#print axioms Gnosis.Verifier.Stream.Helpers.Delta.trans
#print axioms Gnosis.Verifier.Stream.Helpers.Frame.append
#print axioms Gnosis.Verifier.Stream.Helpers.retained
#print axioms Gnosis.Verifier.Stream.Helpers.retain_subset
#print axioms Gnosis.Verifier.Stream.Helpers.Frame.extend
#print axioms Gnosis.Verifier.Stream.Helpers.remaining_subset
#print axioms Gnosis.Verifier.Stream.Helpers.Linked.frame
#print axioms Gnosis.Verifier.Stream.Helpers.checkChain
#print axioms Gnosis.Verifier.Stream.Helpers.Linked.atCalls
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.markers_calls
#print axioms Gnosis.Verifier.Stream.Pool.plain
#print axioms Gnosis.Verifier.Stream.Pool.withoutReads
#print axioms Gnosis.Verifier.Stream.Pool.ready
#print axioms Gnosis.Verifier.Stream.Pool.deliver
#print axioms Gnosis.Verifier.Stream.Pool.effect
#print axioms Gnosis.Verifier.Stream.Pool.effects
#print axioms Gnosis.Verifier.Stream.Pool.Visible.slice
#print axioms Gnosis.Verifier.Stream.Pool.Visible.load
#print axioms Gnosis.Verifier.Stream.Pool.Visible.keep
#print axioms Gnosis.Verifier.Stream.Pool.ReadEffect.visible
#print axioms Gnosis.Verifier.Stream.Pool.Tracks.step
#print axioms Gnosis.Verifier.Stream.Pool.Tracks.path
#print axioms Gnosis.Verifier.Stream.Pool.Tracks.weaken
#print axioms Gnosis.Verifier.Stream.Pool.Tracks.range
#print axioms Gnosis.Verifier.Stream.Pool.send
#print axioms Gnosis.Verifier.Stream.Pool.accesses
#print axioms Gnosis.Verifier.Stream.Pool.noLive
#print axioms Gnosis.Verifier.Stream.ByteFlow.lift
#print axioms Gnosis.Verifier.Stream.ByteFlow.erase
#print axioms Gnosis.Verifier.Stream.ByteFlow.transfer
#print axioms Gnosis.Verifier.Stream.ByteFlow.Rule.append
#print axioms Gnosis.Verifier.Stream.ByteFlow.Rule.endClear
#print axioms Gnosis.Verifier.Stream.ByteFlow.Rule.single
#print axioms Gnosis.Verifier.Stream.ByteFlow.silent
#print axioms Gnosis.Verifier.Stream.ByteFlow.read
#print axioms Gnosis.Verifier.Stream.ByteFlow.advance
#print axioms Gnosis.Verifier.Stream.ByteFlow.write
#print axioms Gnosis.Verifier.Stream.ByteFlow.offer
#print axioms Gnosis.Verifier.Stream.ByteFlow.check
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Observation.memory
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.expansion
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.windowEdge
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.windowShape
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.replayWindows
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.checkWindows
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.flowPath
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.flow
#print axioms Gnosis.Verifier.Stream.WindowAdapter.source
#print axioms Gnosis.Verifier.Stream.WindowAdapter.inputCheck
#print axioms Gnosis.Verifier.Stream.WindowAdapter.loadCheck
#print axioms Gnosis.Verifier.Stream.WindowAdapter.outputCheck
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Matches.slice
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Matches.get
#print axioms Gnosis.Verifier.Stream.WindowAdapter.loadAgreement
#print axioms Gnosis.Verifier.Stream.WindowAdapter.sendAgreement
#print axioms Gnosis.Verifier.Stream.WindowAdapter.receiveAgreement
#print axioms Gnosis.Verifier.Stream.WindowAdapter.receiveSound
#print axioms Gnosis.Verifier.Stream.WindowAdapter.initial
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Represents.get
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Represents.existsBlock
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Slot.keep
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Represents.grow
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Represents.free
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Represents.fill
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Represents.sent
#print axioms Gnosis.Verifier.Stream.WindowAdapter.simulate
#print axioms Gnosis.Verifier.Stream.WindowAdapter.forward
#print axioms Gnosis.Verifier.Stream.WindowAdapter.reproduce
#print axioms Gnosis.Verifier.Stream.WindowAdapter.backward
#print axioms Gnosis.Verifier.Stream.WindowAdapter.replay
#print axioms Gnosis.Verifier.Stream.WindowAdapter.refinement
#print axioms Gnosis.Verifier.Stream.Executions.replayed
#print axioms Gnosis.Verifier.Stream.Helpers.lengthAt
#print axioms Gnosis.Verifier.Stream.Helpers.ChangeSet.fits
#print axioms Gnosis.Verifier.Stream.Helpers.Updates.pure
#print axioms Gnosis.Verifier.Stream.Helpers.ChangeSet.thenStep
#print axioms Gnosis.Verifier.Stream.Helpers.Updates.append
#print axioms Gnosis.Verifier.Stream.Helpers.Updates.read
#print axioms Gnosis.Verifier.Stream.Helpers.checkEffects
#print axioms Gnosis.Verifier.Stream.Helpers.Footprint.meaning
#print axioms Gnosis.Verifier.Stream.Helpers.Footprint.extend
#print axioms Gnosis.Verifier.Stream.Helpers.Footprint.append
#print axioms Gnosis.Verifier.Stream.Helpers.checkFrame
#print axioms Gnosis.Verifier.Stream.Helpers.memory_iff
#print axioms Gnosis.Verifier.Stream.Helpers.Frame.preserved
#print axioms Gnosis.Verifier.Stream.Helpers.verify
#print axioms Gnosis.Verifier.Stream.Helpers.exported
#print axioms Gnosis.Verifier.Stream.Helpers.rules
#print axioms Gnosis.Verifier.Stream.Helpers.Holds.meaning
#print axioms Gnosis.Verifier.Stream.Pool.live
#print axioms Gnosis.Verifier.Stream.Pool.Follows.append
#print axioms Gnosis.Verifier.Stream.Pool.Follows.reuse
#print axioms Gnosis.Verifier.Stream.Pool.check
#print axioms Gnosis.Verifier.Stream.Pool.clean
#print axioms Gnosis.Verifier.Stream.Pool.Reply.included
#print axioms Gnosis.Verifier.Stream.Pool.checkReplies
#print axioms Gnosis.Verifier.Stream.Pool.outputValid
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.poolPath
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.poolOutput
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.frameEdge
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.poolSafety
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Holds.service
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Holds.framed
#print axioms Gnosis.Verifier.Stream.Executions.Verified.helperContracts
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.pathResource
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.lifetime
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.iterations
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Holds.prefixes
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Holds.join
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Holds.answers
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.valid
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.checkEdge
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.sound
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.check
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.certify
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Certified.composition
#print axioms Gnosis.Prover.Reasoning.LoopRule.apply
#print axioms Gnosis.Prover.Reasoning.LoopRule.check
#print axioms Gnosis.Prover.Reasoning.Replayed.portable
#print axioms Gnosis.Prover.Reasoning.Ground.Established.supportAt
#print axioms Gnosis.Prover.Reasoning.Ground.Receipt.soundAt
#print axioms Gnosis.Prover.Reasoning.Ground.Established.support
#print axioms Gnosis.Prover.Reasoning.Ground.Receipt.sound
#print axioms Gnosis.Prover.Reasoning.Ground.checkPacket
#print axioms Gnosis.Prover.Reasoning.Ground.demanded
#print axioms Gnosis.Prover.Reasoning.Ground.Required.holds
#print axioms Gnosis.Prover.Reasoning.Ground.requireFact
#print axioms Gnosis.Prover.Reasoning.Ground.Receipt.extend
#print axioms Gnosis.Prover.Reasoning.Ground.Established.combine
#print axioms Gnosis.Prover.Reasoning.Ground.Receipt.combine
#print axioms Gnosis.Prover.Reasoning.Ground.Trees.transfer
#print axioms Gnosis.Prover.Reasoning.Ground.Trees.exactClaims
#print axioms Gnosis.Prover.Reasoning.Ground.Item.standalone
#print axioms Gnosis.Prover.Reasoning.Ground.Certified.trees
#print axioms Gnosis.Prover.Reasoning.Ground.Certified.output
#print axioms Gnosis.Verifier.Stream.Executions.Verified.loopClaims
#print axioms Gnosis.Verifier.Stream.Executions.Verified.conclusions
#print axioms Gnosis.Verifier.Stream.Executions.Verified.realized
#print axioms Gnosis.Verifier.Stream.Executions.Verified.emitted
#print axioms Gnosis.Prover.Reasoning.solve_sound
#print axioms Gnosis.Prover.Reasoning.Checked.declared
#print axioms Gnosis.Prover.Reasoning.Form.fill_sub
#print axioms Gnosis.Prover.Reasoning.Replayed.sound
#print axioms Gnosis.Prover.Reasoning.Checked.use
#print axioms Gnosis.Verifier.LinkProof.Checked.selectionRule
#print axioms Gnosis.Verifier.LinkProof.Checked.runRule
#print axioms Gnosis.Verifier.LinkProof.Checked.parsingRule
#print axioms Gnosis.Verifier.Cli.OptionCode.longRuns
#print axioms Gnosis.Verifier.Cli.OptionCode.shortRuns
#print axioms Gnosis.Verifier.Cli.OptionCode.classifyAt
#print axioms Gnosis.Verifier.Cli.OptionCode.classified
#print axioms Gnosis.Verifier.Cli.OptionCode.reactRuns
#print axioms Gnosis.Verifier.Cli.OptionCode.iteration
#print axioms Gnosis.Verifier.Cli.OptionCode.parseLoop
#print axioms Gnosis.Verifier.Cli.OptionCode.Linked.parsed
#print axioms Gnosis.Verifier.Cli.OptionCode.Linked.parse
#print axioms Gnosis.Verifier.Cli.OptionCode.frame
#print axioms Gnosis.Verifier.Cli.OptionCode.projects
#print axioms Gnosis.Verifier.Cli.OptionCode.checkFirst
#print axioms Gnosis.Verifier.CliCopy.Checked.select
#print axioms Gnosis.Verifier.CliCopy.Checked.successful
#print axioms Gnosis.Verifier.Stream.Scan.Verified.parsing
#print axioms Gnosis.Verifier.Stream.Symbolic.signed_test
#print axioms Gnosis.Verifier.Stream.Symbolic.positive
#print axioms Gnosis.Verifier.Stream.Symbolic.Term.typed
#print axioms Gnosis.Verifier.Stream.Symbolic.lookup
#print axioms Gnosis.Verifier.Stream.Symbolic.store
#print axioms Gnosis.Verifier.Stream.Symbolic.meets
#print axioms Gnosis.Verifier.Stream.Symbolic.calculate
#print axioms Gnosis.Verifier.Stream.Symbolic.derive
#print axioms Gnosis.Verifier.Stream.Symbolic.check
#print axioms Gnosis.Verifier.Stream.Symbolic.exhaustive
#print axioms Gnosis.Verifier.Stream.Statement.IO.stepLayout
#print axioms Gnosis.Verifier.Stream.Statement.IO.pathLayout
#print axioms Gnosis.Verifier.Stream.Statement.IO.clean
#print axioms Gnosis.Verifier.Stream.Symbolic.Resource.transfer_iff
#print axioms Gnosis.Verifier.Stream.Symbolic.Resource.check
#print axioms Gnosis.Verifier.Stream.Symbolic.Resource.Safe.replay
#print axioms Gnosis.Verifier.Stream.Symbolic.Resource.Safe.observed
#print axioms Gnosis.Verifier.Stream.Symbolic.Resource.Safe.accounted
#print axioms Gnosis.Verifier.Stream.OutputTrace.decimal_nonempty
#print axioms Gnosis.Verifier.Stream.OutputTrace.Send.exact
#print axioms Gnosis.Verifier.Stream.OutputTrace.Path.exact
#print axioms Gnosis.Verifier.Stream.OutputTrace.Path.complete
#print axioms Gnosis.Verifier.Stream.OutputTrace.Valid.possible
#print axioms Gnosis.Verifier.Stream.OutputTrace.Valid.guarantee
#print axioms Gnosis.Verifier.Stream.OutputTrace.encode_inj
#print axioms Gnosis.Verifier.Stream.OutputTrace.decode
#print axioms Gnosis.Verifier.Stream.OutputTrace.agreement
#print axioms Gnosis.Verifier.Stream.ServiceTrace.access
#print axioms Gnosis.Verifier.Stream.ServiceTrace.buffer
#print axioms Gnosis.Verifier.Stream.ServiceTrace.complete
#print axioms Gnosis.Verifier.Stream.Symbolic.Resource.Safe.routed
#print axioms Gnosis.Verifier.Stream.Symbolic.Charge.test
#print axioms Gnosis.Verifier.Stream.Symbolic.Charge.bound
#print axioms Gnosis.Verifier.Stream.Symbolic.Charge.positive
#print axioms Gnosis.Verifier.Stream.Scan.Fold.offer_eq
#print axioms Gnosis.Verifier.Stream.Scan.Fold.render_eq
#print axioms Gnosis.Verifier.Stream.Scan.Fold.observe_eq
#print axioms Gnosis.Verifier.Stream.Scan.Fold.expected_eq
#print axioms Gnosis.Verifier.Cli.Rejected.none
#print axioms Gnosis.Verifier.Cli.outcomes
#print axioms Gnosis.Verifier.Cli.OptionCode.rejectRuns
#print axioms Gnosis.Verifier.Cli.OptionCode.refused
#print axioms Gnosis.Verifier.Cli.OptionCode.rejectLoop
#print axioms Gnosis.Verifier.Stream.Quote.valid
#print axioms Gnosis.Verifier.Cli.OptionCode.Exit.Message.sanitized
#print axioms Gnosis.Verifier.Cli.OptionCode.Exit.Message.services
#print axioms Gnosis.Verifier.Cli.OptionCode.Exit.Message.concrete
#print axioms Gnosis.Verifier.Cli.OptionCode.Exit.returns
#print axioms Gnosis.Verifier.Cli.OptionCode.Exit.sound
#print axioms Gnosis.Verifier.Cli.OptionCode.Exit.Guarantee.total
#print axioms Gnosis.Verifier.Stream.Exits.oracle
#print axioms Gnosis.Verifier.Stream.Scan.Emitted.exitClaims
#print axioms Gnosis.Verifier.Cli.OptionCode.Projection.total
#print axioms Gnosis.Verifier.Cli.OptionCode.Projection.values
#print axioms Gnosis.Verifier.Cli.OptionCode.Projection.branch
#print axioms Gnosis.Verifier.Cli.OptionCode.Projection.check
#print axioms Gnosis.Verifier.Cli.OptionCode.Projection.reached
#print axioms Gnosis.Verifier.Cli.OptionCode.Projection.Slots.read
#print axioms Gnosis.Verifier.Cli.OptionCode.Tree.Located.operands
#print axioms Gnosis.Verifier.Stream.Symbolic.Silent.replay
#print axioms Gnosis.Verifier.Stream.Symbolic.Silent.Checked.continue
#print axioms Gnosis.Verifier.Cli.OptionCode.Tree.Located.probe
#print axioms Gnosis.Verifier.Cli.OptionCode.Tree.Located.continue
#print axioms Gnosis.Verifier.Cli.OptionCode.Tree.Arrived.wrap
#print axioms Gnosis.Verifier.Cli.OptionCode.Tree.Early.excludes
#print axioms Gnosis.Verifier.Stream.Exits.Outcomes.admitted
#print axioms Gnosis.Verifier.Stream.Commands.Verified.arrival
#print axioms Gnosis.Verifier.Cli.OptionCode.Tree.leaf
#print axioms Gnosis.Verifier.Cli.OptionCode.Tree.Gate.step
#print axioms Gnosis.Verifier.Cli.OptionCode.Tree.branches
#print axioms Gnosis.Verifier.Cli.OptionCode.Tree.group
#print axioms Gnosis.Verifier.Cli.OptionCode.Tree.checkNode
#print axioms Gnosis.Verifier.Cli.OptionCode.Tree.total
#print axioms Gnosis.Verifier.Stream.Exits.direct
#print axioms Gnosis.Verifier.Stream.Exits.resume
#print axioms Gnosis.Verifier.Stream.Exits.via
#print axioms Gnosis.Verifier.CliCopy.Emitted.exitClaims
#print axioms Gnosis.Verifier.Stream.Commands.verify
#print axioms Gnosis.Verifier.Stream.Commands.Verified.emitted
#print axioms Gnosis.Verifier.Stream.Scan.Fold.cover
#print axioms Gnosis.Verifier.Stream.Symbolic.change
#print axioms Gnosis.Verifier.Stream.Symbolic.Chain.loop
#print axioms Gnosis.Verifier.Stream.Echo.valid
#print axioms Gnosis.Verifier.Stream.Scan.block_valid
#print axioms Gnosis.Verifier.Stream.ServiceTrace.compose
#print axioms Gnosis.Verifier.Stream.Scan.Fold.visitsExist
#print axioms Gnosis.Verifier.Stream.Scan.Fold.edgeRun
#print axioms Gnosis.Verifier.Stream.Scan.Fold.chain
#print axioms Gnosis.Verifier.Stream.Scan.Fold.iterate
#print axioms Gnosis.Verifier.Stream.Scan.Fold.entry
#print axioms Gnosis.Verifier.Stream.Scan.Fold.piece
#print axioms Gnosis.Verifier.Stream.Scan.Fold.release
#print axioms Gnosis.Verifier.Stream.Scan.Fold.replayRecord
#print axioms Gnosis.Verifier.Stream.Scan.Fold.resources
#print axioms Gnosis.Verifier.Stream.Scan.Fold.probesOK
#print axioms Gnosis.Verifier.Stream.Scan.Fold.accessRun
#print axioms Gnosis.Verifier.Stream.Scan.Fold.protocol
#print axioms Gnosis.Verifier.Stream.Scan.Fold.services
#print axioms Gnosis.Verifier.Stream.Scan.Fold.bound
#print axioms Gnosis.Verifier.Stream.Scan.Fold.sums
#print axioms Gnosis.Verifier.Stream.Scan.Fold.accounting
#print axioms Gnosis.Verifier.Stream.Scan.Fold.oracle
#print axioms Gnosis.Verifier.Stream.Scan.Fold.check
#print axioms Gnosis.Verifier.Stream.Scan.Emitted.foldClaims
#print axioms Gnosis.Verifier.Stream.Symbolic.Resource.Safe.output
#print axioms Gnosis.Verifier.Cli.OptionCode.Paths.length_case
#print axioms Gnosis.Verifier.Cli.OptionCode.Paths.present
#print axioms Gnosis.Verifier.Cli.OptionCode.Paths.assumptions
#print axioms Gnosis.Verifier.Cli.OptionCode.Paths.independent
#print axioms Gnosis.Verifier.Cli.OptionCode.Paths.resume
#print axioms Gnosis.Verifier.Cli.OptionCode.Paths.firstByte
#print axioms Gnosis.Verifier.Cli.OptionCode.Paths.valid
#print axioms Gnosis.Verifier.Cli.OptionCode.Paths.inhabit
#print axioms Gnosis.Verifier.Stream.Scan.Reads.preserve
#print axioms Gnosis.Verifier.Stream.Scan.Reads.segment
#print axioms Gnosis.Verifier.Stream.Scan.Reads.changeFrame
#print axioms Gnosis.Verifier.Stream.Scan.summary_valid
#print axioms Gnosis.Verifier.Stream.Scan.Paths.cases_sound
#print axioms Gnosis.Verifier.Stream.Scan.Paths.realized
#print axioms Gnosis.Verifier.Stream.Scan.Paths.Checked.conclusions
#print axioms Gnosis.Verifier.Stream.Scan.Emitted.pathClaims
#print axioms Gnosis.Verifier.Cli.Grammar.agreement
#print axioms Gnosis.Verifier.Cli.Grammar.reviewed_iff
#print axioms Gnosis.Verifier.Stream.Scan.Verified.arguments
#print axioms Gnosis.Verifier.Cli.Verified.invoke_iff
#print axioms Gnosis.Verifier.Cli.Invocation.accounting
#print axioms Gnosis.Verifier.Cli.Verified.linked
#print axioms Gnosis.Verifier.Cli.Verified.emitted
#print axioms Gnosis.Verifier.CliCopy.Checked.guarantee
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
#print axioms Gnosis.Compiler.Machine.Below.trans
#print axioms Gnosis.Compiler.Machine.Below.complete
#print axioms Gnosis.Compiler.Machine.Below.plays
#print axioms Gnosis.Compiler.Machine.Blocks.expression
#print axioms Gnosis.Compiler.Machine.Blocks.operands
#print axioms Gnosis.Compiler.Machine.Blocks.layout_length
#print axioms Gnosis.Compiler.Machine.Blocks.execute_mono
#print axioms Gnosis.Compiler.Machine.Blocks.emit_ordered
#print axioms Gnosis.Compiler.Machine.Blocks.layout_valid
#print axioms Gnosis.Compiler.Machine.Blocks.wellFormed
#print axioms Gnosis.Compiler.Machine.Blocks.simulation
#print axioms Gnosis.Compiler.Machine.Blocks.statement
#print axioms Gnosis.Compiler.Machine.Blocks.execution
#print axioms Gnosis.Compiler.Machine.Named.Flat.safe
#print axioms Gnosis.Compiler.Machine.Named.Flat.Safe.resolve
#print axioms Gnosis.Compiler.Machine.Named.Flat.disjoint
#print axioms Gnosis.Compiler.Machine.Named.Flat.printed
#print axioms Gnosis.Compiler.Machine.Named.Flat.Safe.jump
#print axioms Gnosis.Compiler.Machine.Named.Flat.Storage.initial
#print axioms Gnosis.Compiler.Machine.Named.Flat.Storage.load
#print axioms Gnosis.Compiler.Machine.Named.Flat.Storage.assign
#print axioms Gnosis.Compiler.Machine.Named.Flat.localRead
#print axioms Gnosis.Compiler.Machine.Named.Flat.evalLine
#print axioms Gnosis.Compiler.Machine.Named.Flat.resolve
#print axioms Gnosis.Compiler.Machine.Named.Flat.jump
#print axioms Gnosis.Compiler.Machine.Named.Flat.chunk
#print axioms Gnosis.Compiler.Machine.Named.Flat.branch
#print axioms Gnosis.Compiler.Machine.Named.Flat.conditional
#print axioms Gnosis.Compiler.Machine.Named.Flat.loop
#print axioms Gnosis.Compiler.Machine.Named.Flat.returning
#print axioms Gnosis.Compiler.Machine.Named.Flat.addressOf
#print axioms Gnosis.Compiler.Machine.Named.Flat.storeChunk
#print axioms Gnosis.Compiler.Machine.Named.Flat.adjacent
#print axioms Gnosis.Compiler.Machine.Named.Flat.invoke
#print axioms Gnosis.Compiler.Machine.Named.Flat.setupCorrect
#print axioms Gnosis.Compiler.Machine.Named.Flat.enter
#print axioms Gnosis.Compiler.Machine.Named.Flat.startFrame
#print axioms Gnosis.Compiler.Machine.Named.Flat.callReturn
#print axioms Gnosis.Compiler.Machine.Named.safeImage
#print axioms Gnosis.Compiler.Machine.Named.Flat.setupLength
#print axioms Gnosis.Compiler.Machine.Named.Flat.enterFrame
#print axioms Gnosis.Compiler.Machine.Named.Flat.chunkEval
#print axioms Gnosis.Compiler.Machine.Named.Flat.skipChunk
#print axioms Gnosis.Compiler.Machine.Named.Flat.functionCase
#print axioms Gnosis.Compiler.Machine.Named.Flat.simulation
#print axioms Gnosis.Compiler.Machine.Named.Flat.execution
#print axioms Gnosis.Compiler.Machine.Named.Flat.correspondence
#print axioms Gnosis.Compiler.Machine.Named.Flat.Corresponds.complete
#print axioms Gnosis.Compiler.Machine.Named.Flat.safety
#print axioms Gnosis.Compiler.Machine.Named.Flat.checked
#print axioms Gnosis.Compiler.Machine.Named.Flat.safeEntry
#print axioms Gnosis.Compiler.Machine.IR.validated
#print axioms Gnosis.Compiler.Machine.IR.Pattern.Request.literal
#print axioms Gnosis.Compiler.Machine.IR.Pattern.argumentsAt
#print axioms Gnosis.Compiler.Machine.IR.Pattern.Preserved.trans
#print axioms Gnosis.Compiler.Machine.IR.Pattern.Arrives.store
#print axioms Gnosis.Compiler.Machine.IR.Pattern.label
#print axioms Gnosis.Compiler.Machine.IR.Pattern.Matches.aligned
#print axioms Gnosis.Compiler.Machine.IR.Pattern.Matches.possible
#print axioms Gnosis.Compiler.Machine.IR.Pattern.covers
#print axioms Gnosis.Compiler.Machine.IR.Pattern.Region.Pass.trans
#print axioms Gnosis.Compiler.Machine.IR.Pattern.Region.check
#print axioms Gnosis.Compiler.Machine.IR.Pattern.Models.putAt
#print axioms Gnosis.Compiler.Machine.IR.Pattern.Aligned.storeAt
#print axioms Gnosis.Compiler.Machine.IR.Pattern.Models.writeAt
#print axioms Gnosis.Compiler.Machine.IR.Pattern.fetch
#print axioms Gnosis.Compiler.Machine.IR.Pattern.concrete
#print axioms Gnosis.Compiler.Machine.IR.Pattern.inputs
#print axioms Gnosis.Compiler.Machine.IR.Pattern.arithmetic
#print axioms Gnosis.Compiler.Machine.IR.Pattern.position
#print axioms Gnosis.Compiler.Machine.IR.Pattern.initial
#print axioms Gnosis.Compiler.Machine.IR.Pattern.bindAfter
#print axioms Gnosis.Compiler.Machine.IR.Pattern.slice
#print axioms Gnosis.Compiler.Machine.IR.Extends.toBelow
#print axioms Gnosis.Compiler.HeapIR.Prefix.tracks
#print axioms Gnosis.Compiler.HeapIR.Prefix.resources
#print axioms Gnosis.Compiler.HeapIR.Prefix.before
#print axioms Gnosis.Compiler.HeapIR.Drives.prefix
#print axioms Gnosis.Compiler.HeapIR.Executes.prefixes
#print axioms Gnosis.Compiler.Machine.IR.validatedWith
#print axioms Gnosis.Compiler.Machine.IR.validityWith
#print axioms Gnosis.Compiler.Machine.IR.executeLater
#print axioms Gnosis.Compiler.HeapIR.roundTrip
#print axioms Gnosis.Compiler.HeapIR.interface
#print axioms Gnosis.Compiler.HeapIR.linkage
#print axioms Gnosis.Compiler.HeapIR.Drives.follows
#print axioms Gnosis.Compiler.HeapIR.Drives.unique
#print axioms Gnosis.Compiler.HeapIR.Runs.unique
#print axioms Gnosis.Compiler.HeapIR.Executes.stable
#print axioms Gnosis.Compiler.HeapIR.Executes.all
#print axioms Gnosis.Compiler.HeapIR.play
#print axioms Gnosis.Compiler.HeapIR.validate
#print axioms Gnosis.Compiler.Machine.IR.IntegerModel.signedValue
#print axioms Gnosis.Compiler.Machine.IR.IntegerModel.agreement
#print axioms Gnosis.Compiler.Machine.IR.IntegerModel.operation
#print axioms Gnosis.Compiler.Machine.IR.IntegerModel.storage
#print axioms Gnosis.Compiler.Machine.IR.IntegerModel.word32
#print axioms Gnosis.Compiler.Machine.IR.IntegerModel.word64
#print axioms Gnosis.Verifier.MemoryWorkflow.Verified.claims
#print axioms Gnosis.Verifier.MemoryWorkflow.Verified.inhabited
#print axioms Gnosis.Verifier.MemoryWorkflow.Verified.program
#print axioms Gnosis.Compiler.Machine.IR.Tracks.step
#print axioms Gnosis.Compiler.Machine.IR.scopeAt
#print axioms Gnosis.Compiler.Machine.IR.validity
#print axioms Gnosis.Compiler.Machine.IR.defined
#print axioms Gnosis.Compiler.Machine.IR.confirmed
#print axioms Gnosis.Compiler.Machine.IR.read
#print axioms Gnosis.Compiler.Machine.IR.registersWrite
#print axioms Gnosis.Compiler.Machine.IR.argsRead
#print axioms Gnosis.Compiler.Machine.IR.addresses
#print axioms Gnosis.Compiler.Machine.IR.localLoad
#print axioms Gnosis.Compiler.Machine.IR.addressLabel
#print axioms Gnosis.Compiler.Machine.IR.lookupImage
#print axioms Gnosis.Compiler.Machine.IR.instruction
#print axioms Gnosis.Compiler.Machine.IR.setupImage
#print axioms Gnosis.Compiler.Machine.IR.enterImage
#print axioms Gnosis.Compiler.Machine.IR.jumpImage
#print axioms Gnosis.Compiler.Machine.IR.bodyImage
#print axioms Gnosis.Compiler.Machine.IR.startImage
#print axioms Gnosis.Compiler.Machine.IR.callable
#print axioms Gnosis.Compiler.Machine.IR.callImage
#print axioms Gnosis.Compiler.Machine.IR.storeImage
#print axioms Gnosis.Compiler.Machine.IR.segmentImage
#print axioms Gnosis.Compiler.Machine.IR.related
#print axioms Gnosis.Compiler.Machine.IR.execution
#print axioms Gnosis.Compiler.Machine.IR.replay
#print axioms Gnosis.Compiler.Machine.IR.certified
#print axioms Gnosis.Compiler.Machine.IR.checked
#print axioms Gnosis.Compiler.Machine.Named.decoded
#print axioms Gnosis.Verifier.Stream.ABI.source
#print axioms Gnosis.Verifier.Stream.ABI.signatures
#print axioms Gnosis.Verifier.Stream.ABI.entryType
#print axioms Gnosis.Verifier.Stream.ABI.namesUnique
#print axioms Gnosis.Verifier.Stream.ABI.linkage
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.source
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.allowed
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.allocation
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.noWrap
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.keys
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.absent
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.change
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.editValid
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.addValid
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.abstractReplace
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.abstractPush
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.preserve
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.abstractRead
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.stepAgreement
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.agreement
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.initial
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.empty
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.finalState
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.refinement
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Attempts.source
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Attempts.retry_iff
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Attempts.unchanged
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Attempts.mismatch
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Attempts.erasure
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Attempts.refinement
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Attempts.expansion
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Attempts.insertion
#print axioms Gnosis.Verifier.Stream.EntryCase.fileTransfer
#print axioms Gnosis.Compiler.Machine.Scalar.compile
#print axioms Gnosis.Compiler.Machine.Scalar.selected
#print axioms Gnosis.Compiler.Machine.Scalar.Live.add
#print axioms Gnosis.Compiler.Machine.Scalar.correspondence
#print axioms Gnosis.Compiler.Machine.Scalar.expression
#print axioms Gnosis.Compiler.Machine.Scalar.apart
#print axioms Gnosis.Compiler.Machine.Scalar.Ready.load
#print axioms Gnosis.Compiler.Machine.Scalar.Ready.assign
#print axioms Gnosis.Compiler.Machine.Scalar.Ready.extend
#print axioms Gnosis.Compiler.Machine.Scalar.Ready.leave
#print axioms Gnosis.Compiler.Machine.Scalar.enter
#print axioms Gnosis.Compiler.Machine.Scalar.ordered
#print axioms Gnosis.Compiler.Machine.Named.lower
#print axioms Gnosis.Compiler.Machine.Named.build
#print axioms Gnosis.Compiler.Machine.Named.enter
#print axioms Gnosis.Compiler.Machine.Named.assign
#print axioms Gnosis.Compiler.Machine.Named.extend
#print axioms Gnosis.Compiler.Machine.Named.leave
#print axioms Gnosis.Compiler.Machine.Named.Selected.eval_eq
#print axioms Gnosis.Compiler.Machine.Named.lookup
#print axioms Gnosis.Compiler.Machine.Named.simulation
#print axioms Gnosis.Compiler.Machine.Named.Image.execution
#print axioms Gnosis.Compiler.Machine.Named.rendered
#print axioms Gnosis.Compiler.Machine.Named.checked
#print axioms Gnosis.Compiler.Machine.Named.ready
#print axioms Gnosis.Compiler.Machine.Named.arguments_fit
#print axioms Gnosis.Compiler.Machine.Named.sound
#print axioms Gnosis.Compiler.Machine.Named.interface
#print axioms Gnosis.Compiler.Machine.Named.execution
#print axioms Gnosis.Compiler.Machine.Named.text_valid
#print axioms Gnosis.Compiler.Machine.Named.safeEntry
#print axioms Gnosis.Compiler.Machine.Scalar.Filled.read
#print axioms Gnosis.Compiler.Machine.Scalar.Filled.args
#print axioms Gnosis.Compiler.Machine.Scalar.instruction
#print axioms Gnosis.Compiler.Machine.Scalar.sequence
#print axioms Gnosis.Compiler.Machine.Scalar.expressionSafe
#print axioms Gnosis.Compiler.Machine.Scalar.Safe.follow
#print axioms Gnosis.Compiler.Machine.Scalar.Safe.noFault
#print axioms Gnosis.Verifier.Cli.Adapter.startup
#print axioms Gnosis.Verifier.Cli.Adapter.selection
#print axioms Gnosis.Verifier.Cli.Adapter.byte
#print axioms Gnosis.Verifier.Cli.Adapter.selectSL
#print axioms Gnosis.Verifier.Cli.Adapter.byteSL
#print axioms Gnosis.Verifier.Cli.Adapter.step
#print axioms Gnosis.Verifier.Cli.Adapter.trace
#print axioms Gnosis.Verifier.Cli.Adapter.source
#print axioms Gnosis.Verifier.Cli.Adapter.refinement
#print axioms Gnosis.Verifier.Cli.Adapter.probes
#print axioms Gnosis.Verifier.Cli.Adapter.handoff
#print axioms Gnosis.Verifier.Cli.Adapter.access
#print axioms Gnosis.Verifier.Cli.Adapter.named
#print axioms Gnosis.Verifier.Cli.Adapter.backed
#print axioms Gnosis.Verifier.Stream.Commands.Verified.arguments
#print axioms Gnosis.Verifier.Stream.EntryCase.emitted
#print axioms Gnosis.Verifier.Stream.EntryCase.flatTransfer
#print axioms Gnosis.Verifier.Stream.Executions.Verified.loopBuild
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.projection
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.responds
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.request
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.compareRuns
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.advance
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.reconstruct
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.sameLayout
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.clear
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.inclusion
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.supply
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.supplied
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.determined
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.cancel
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.aligned
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.good
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.resume
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.extendAttempts
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.residual
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.nextRequest
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.fileFits
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.recoverPrefix
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.continuation
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.direct
#print axioms Gnosis.Verifier.Stream.Executions.inhabitedRuns
#print axioms Gnosis.Verifier.Stream.Executions.Verified.included
#print axioms Gnosis.Verifier.Stream.Schedule.close_owns
#print axioms Gnosis.Verifier.Stream.Schedule.Legal.resources
#print axioms Gnosis.Verifier.Stream.Schedule.Legal.linear
#print axioms Gnosis.Verifier.Stream.Exchange.run
#print axioms Gnosis.Verifier.Stream.Exchange.reorder_perm
#print axioms Gnosis.Verifier.Stream.Exchange.lift
#print axioms Gnosis.Verifier.Stream.Exchange.transport
#print axioms Gnosis.Verifier.Stream.Symbolic.Block.Valid.exchange
#print axioms Gnosis.Verifier.Stream.Symbolic.checkGuard
#print axioms Gnosis.Verifier.Stream.Scan.Verified.selection
#print axioms Gnosis.Verifier.Stream.Scan.Verified.legal
#print axioms Gnosis.Verifier.Stream.Scan.Verified.run
#print axioms Gnosis.Verifier.Stream.Schedule.shareStep
#print axioms Gnosis.Verifier.Stream.Schedule.sharePath
#print axioms Gnosis.Verifier.Stream.Schedule.Legal.shared
#print axioms Gnosis.Verifier.Stream.Schedule.agreeByte
#print axioms Gnosis.Verifier.Stream.Schedule.observeLoad
#print axioms Gnosis.Verifier.Stream.Schedule.borrow
#print axioms Gnosis.Verifier.Stream.Schedule.noBorrow
#print axioms Gnosis.Verifier.Stream.Schedule.borrowedLoad
#print axioms Gnosis.Verifier.Stream.Schedule.frame
#print axioms Gnosis.Verifier.Stream.Schedule.framePath
#print axioms Gnosis.Verifier.Stream.File.compatibleSelf
#print axioms Gnosis.Verifier.Stream.File.determine
#print axioms Gnosis.Verifier.Stream.File.transfer
#print axioms Gnosis.Verifier.Stream.File.Transfers.realizes
#print axioms Gnosis.Verifier.Stream.File.Transfers.family
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.address
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.unique
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.bypass
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.release
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.freed
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.allocate
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.overwrite
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.preserve
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.load
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.placedRun
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.refinement
#print axioms Gnosis.Verifier.Stream.Schedule.Legal.physical
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.grants
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.encode_ok
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.splice
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.initialStore
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.free
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.present
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.roundTrip
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.initialModels
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.loadBound
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.storeLoad
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.commit_agrees
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.free
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.Released.noRepeat
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.insert
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.advance
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.execute
#print axioms Gnosis.Verifier.Stream.Schedule.checkedRegistry
#print axioms Gnosis.Verifier.Stream.Schedule.checkedSize
#print axioms Gnosis.Verifier.Stream.Schedule.checkedPlacement
#print axioms Gnosis.Verifier.ApiTheory.typed
#print axioms Gnosis.Verifier.ApiTheory.frame
#print axioms Gnosis.Verifier.ApiTheory.invariant
#print axioms Gnosis.Verifier.ApiTheory.follows.trace
#print axioms Gnosis.Verifier.ApiTheory.Verified.claims
#print axioms Gnosis.Verifier.ApiTheory.Refines.trace
#print axioms Gnosis.Verifier.ApiTheory.Refines.initial
#print axioms Gnosis.Verifier.ApiTheory.Refines.safe
#print axioms Gnosis.Verifier.ApiTheory.Refines.framed
#print axioms Gnosis.Verifier.ApiTheory.link
#print axioms Gnosis.Verifier.ApiTheory.external
#print axioms Gnosis.Verifier.ApiTheory.External.typed
#print axioms Gnosis.Verifier.ApiTheory.External.trace
#print axioms Gnosis.Verifier.ApiTheory.External.accepts_iff
#print axioms Gnosis.Verifier.ApiTheory.ProgramLink.claims
#print axioms Gnosis.Verifier.ApiTheory.ProgramLink.usedFamily
#print axioms Gnosis.Verifier.ApiTheory.connect
#print axioms Gnosis.Verifier.ApiTheory.ProgramLink.invoked
#print axioms Gnosis.Verifier.ApiTheory.External.pre_iff
#print axioms Gnosis.Verifier.ApiTheory.External.prepend
#print axioms Gnosis.Verifier.ApiTheory.Simulation.sound
#print axioms Gnosis.Verifier.ApiTheory.loopFile
#print axioms Gnosis.Verifier.ApiTheory.certifyLoops
#print axioms Gnosis.Verifier.ApiTheory.checkProgramLink
#print axioms Gnosis.Verifier.Cli.OptionCode.StopsAt.unique
#print axioms Gnosis.Verifier.Cli.OptionCode.Key.unique
#print axioms Gnosis.Verifier.Cli.OptionCode.Exit.GuaranteeUsing.total
#print axioms Gnosis.Verifier.Release.Driver.paired
#print axioms Gnosis.Verifier.Stream.Scan.Driver.select
#print axioms Gnosis.Verifier.Stream.Scan.Driver.Selection.matchesEmpty
#print axioms Gnosis.Verifier.Stream.Scan.Driver.Selection.reads
#print axioms Gnosis.Verifier.Stream.Scan.Driver.attemptedCanonical
#print axioms Gnosis.Verifier.Stream.Scan.Driver.Claims.stdin
#print axioms Gnosis.Verifier.Stream.Scan.Driver.Claims.operands
#print axioms Gnosis.Verifier.Stream.Scan.Driver.Claims.total
#print axioms Gnosis.Verifier.Release.Driver.inspect
#print axioms Gnosis.Verifier.Release.Driver.check
#print axioms Gnosis.Verifier.Release.Driver.Checked.interaction
#print axioms Gnosis.Verifier.Release.Driver.guarantee
#print axioms Gnosis.Verifier.Release.Driver.sameRow
#print axioms Gnosis.Verifier.Release.Driver.Checked.aligned
#print axioms Gnosis.Verifier.Release.Driver.replacement
#print axioms Gnosis.Verifier.Release.Driver.compare
#print axioms Gnosis.Verifier.FileProof.Reader.servicePath
#print axioms Gnosis.Verifier.FileProof.Reader.selectedReader
#print axioms Gnosis.Verifier.FileProof.Reader.collect
#print axioms Gnosis.Verifier.FileProof.Reader.accurateCalls
#print axioms Gnosis.Verifier.FileProof.Reader.constantValue
#print axioms Gnosis.Verifier.FileProof.Reader.splice
#print axioms Gnosis.Verifier.FileProof.Reader.prepare
#print axioms Gnosis.Verifier.FileProof.Reader.interaction
#print axioms Gnosis.Verifier.FileProof.Reader.selectedOutcome
#print axioms Gnosis.Verifier.FileProof.Reader.satisfies
#print axioms Gnosis.Verifier.FileProof.Reader.replayAt
#print axioms Gnosis.Verifier.FileProof.Reader.resolve
#print axioms Gnosis.Verifier.FileProof.Reader.applies_iff
#print axioms Gnosis.Verifier.FileProof.Reader.caseCheck
#print axioms Gnosis.Verifier.FileProof.Reader.checkExamples
#print axioms Gnosis.Verifier.FileProof.Reader.checkCoverage
#print axioms Gnosis.Verifier.FileProof.Reader.checkCommands
#print axioms Gnosis.Verifier.FileProof.Reader.Commands.guarantee
#print axioms Gnosis.Verifier.FileProof.Reader.Commands.paired
#print axioms Gnosis.Verifier.FileProof.Reader.supportedOf
#print axioms Gnosis.Verifier.FileProof.Reader.Match.same
#print axioms Gnosis.Verifier.FileProof.Reader.Match.parsed
#print axioms Gnosis.Verifier.FileProof.Reader.together
#print axioms Gnosis.Verifier.FileProof.Reader.equivalent
#print axioms Gnosis.Verifier.FileProof.Reader.Commands.replacement
#print axioms Gnosis.Verifier.FileProof.Reader.checkDispatch
#print axioms Gnosis.Verifier.FileProof.Reader.checkState
#print axioms Gnosis.Verifier.FileProof.Reader.selectedJob
#print axioms Gnosis.Verifier.FileProof.Reader.live
#print axioms Gnosis.Verifier.Stream.Statement.IO.Step.keys
#print axioms Gnosis.Verifier.Stream.Statement.IO.Step.compatible
#print axioms Gnosis.Verifier.Stream.Statement.IO.framePath
#print axioms Gnosis.Verifier.Stream.Statement.IO.frameTransfers
#print axioms Gnosis.Verifier.Stream.Scan.Reads.stable
#print axioms Gnosis.Verifier.Stream.Symbolic.Resource.Accounted.framed
#print axioms Gnosis.Verifier.FileProof.Reader.possible
#print axioms Gnosis.Verifier.FileProof.Reader.addZero
#print axioms Gnosis.Verifier.FileProof.Reader.plus
#print axioms Gnosis.Verifier.FileProof.Reader.subOne
#print axioms Gnosis.Verifier.FileProof.Reader.checkByte
#print axioms Gnosis.Verifier.FileProof.Reader.beginCheck
#print axioms Gnosis.Verifier.FileProof.Reader.againCheck
#print axioms Gnosis.Verifier.FileProof.Reader.stopCheck
#print axioms Gnosis.Verifier.FileProof.Reader.casesFor
#print axioms Gnosis.Verifier.FileProof.Reader.checkSteps
#print axioms Gnosis.Verifier.FileProof.Reader.Steps.chunkPass
#print axioms Gnosis.Verifier.FileProof.Reader.Steps.readPass
#print axioms Gnosis.Verifier.FileProof.Reader.Steps.correct
#print axioms Gnosis.Verifier.FileProof.Reader.Correct.inhabited
#print axioms Gnosis.Verifier.FileProof.Reader.startCheck
#print axioms Gnosis.Verifier.FileProof.Reader.restore
#print axioms Gnosis.Verifier.FileProof.Reader.Starts.read
#print axioms Gnosis.Verifier.FileProof.Reader.Starts.framed
#print axioms Gnosis.Verifier.FileProof.Reader.encode
#print axioms Gnosis.Verifier.FileProof.Reader.encodeArgs
#print axioms Gnosis.Verifier.FileProof.Reader.encodeTrace
#print axioms Gnosis.Verifier.FileProof.Reader.checkReturn
#print axioms Gnosis.Verifier.FileProof.Reader.checkExit
#print axioms Gnosis.Verifier.FileProof.Reader.checkDirect
#print axioms Gnosis.Verifier.FileProof.Reader.completed
#print axioms Gnosis.Verifier.FileProof.Reader.valid
#print axioms Gnosis.Verifier.FileProof.Reader.services
#print axioms Gnosis.Verifier.FileProof.Reader.checkJob
#print axioms Gnosis.Verifier.FileProof.Reader.fact
#print axioms Gnosis.Verifier.FileProof.Reader.checkFact
#print axioms Gnosis.Verifier.FileProof.Reader.parse
#print axioms Gnosis.Verifier.FileProof.Reader.Checked.guarantee
#print axioms Gnosis.Verifier.FileProof.Reader.Checked.paired
#print axioms Gnosis.Verifier.FileProof.Reader.Checked.replacement
#print axioms Gnosis.Verifier.FileProof.Reader.check
#print axioms Gnosis.Verifier.FileProof.Export.scan
#print axioms Gnosis.Verifier.FileProof.Loops.Fact.compatible
#print axioms Gnosis.Verifier.FileProof.Loops.Fact.recover
#print axioms Gnosis.Verifier.FileProof.Loops.Fact.included
#print axioms Gnosis.Verifier.FileProof.Loops.Fact.continuable
#print axioms Gnosis.Verifier.FileProof.Loops.Fact.inhabited
#print axioms Gnosis.Verifier.FileProof.Loops.Fact.services
#print axioms Gnosis.Verifier.FileProof.Loops.Checked.services
#print axioms Gnosis.Verifier.FileProof.Loops.Fact.transfer
#print axioms Gnosis.Verifier.FileProof.Loops.Checked.sameService
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.recorded
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.continueWith
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.checkInvariant
#print axioms Gnosis.Verifier.FileProof.Loops.meaning
#print axioms Gnosis.Verifier.FileProof.Loops.covers
#print axioms Gnosis.Verifier.FileProof.Loops.checkVisit
#print axioms Gnosis.Verifier.FileProof.Loops.code_eq
#print axioms Gnosis.Verifier.FileProof.Loops.startCheck
#print axioms Gnosis.Verifier.FileProof.Loops.exitCheck
#print axioms Gnosis.Verifier.FileProof.Loops.edgeCheck
#print axioms Gnosis.Verifier.FileProof.Loops.iterate
#print axioms Gnosis.Verifier.FileProof.Loops.inductionStep
#print axioms Gnosis.Verifier.FileProof.Loops.attach
#print axioms Gnosis.Verifier.FileProof.Loops.sound
#print axioms Gnosis.Verifier.FileProof.Loops.chain
#print axioms Gnosis.Verifier.FileProof.Loops.proof
#print axioms Gnosis.Verifier.FileProof.Loops.checkFact
#print axioms Gnosis.Verifier.FileProof.Loops.Checked.guarantee
#print axioms Gnosis.Verifier.FileProof.Loops.check
#print axioms Gnosis.Verifier.FileProof.Loops.shared
#print axioms Gnosis.Verifier.FileProof.Loops.Checked.paired
#print axioms Gnosis.Verifier.FileProof.Loops.Checked.replacement
#print axioms Gnosis.Verifier.FileProof.Loops.invoked
#print axioms Gnosis.Verifier.FileProof.Loops.Linked.guarantee
#print axioms Gnosis.Verifier.FileProof.Loops.link
#print axioms Gnosis.Verifier.FileProof.Devices.route
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.joinPath
#print axioms Gnosis.Verifier.ApiTheory.Product.checkLoop
#print axioms Gnosis.Verifier.FileProof.Streams.Checked.paired
#print axioms Gnosis.Verifier.FileProof.Heap.Checked.paired
#print axioms Gnosis.Verifier.ApiTheory.Product.invocation
#print axioms Gnosis.Verifier.ApiTheory.Product.checkPath
#print axioms Gnosis.Verifier.FileProof.Devices.Linked.guarantee
#print axioms Gnosis.Verifier.FileProof.Devices.check
#print axioms Gnosis.Verifier.FileProof.Streams.consume
#print axioms Gnosis.Verifier.Stream.File.includedOfReplay
#print axioms Gnosis.Verifier.FileProof.Streams.fact
#print axioms Gnosis.Verifier.FileProof.Streams.checkRow
#print axioms Gnosis.Verifier.FileProof.Streams.Checked.guarantee
#print axioms Gnosis.Verifier.FileProof.Streams.check
#print axioms Gnosis.Verifier.FileProof.Heap.consume
#print axioms Gnosis.Verifier.FileProof.Heap.fact
#print axioms Gnosis.Verifier.FileProof.Heap.Checked.guarantee
#print axioms Gnosis.Verifier.FileProof.Heap.check
#print axioms Gnosis.Verifier.FileProof.Streams.shared
#print axioms Gnosis.Verifier.FileProof.Streams.Checked.replacement
#print axioms Gnosis.Verifier.FileProof.Heap.sameHeap
#print axioms Gnosis.Verifier.FileProof.Heap.shared
#print axioms Gnosis.Verifier.FileProof.Heap.Checked.replacement
#print axioms Gnosis.Verifier.Release.Evidence.exportExecutions
#print axioms Gnosis.Verifier.MemoryWorkflow.Build.Holds.agreement
#print axioms Gnosis.Verifier.MemoryWorkflow.Build.checkCase
#print axioms Gnosis.Verifier.MemoryWorkflow.Build.Artifact.guarantee
#print axioms Gnosis.Verifier.MemoryWorkflow.Build.build
#print axioms Gnosis.Verifier.Stream.Schedule.restored
#print axioms Gnosis.Verifier.Stream.Schedule.checkRestored
#print axioms Gnosis.Verifier.MemoryWorkflow.Mixed.Verified.resources
#print axioms Gnosis.Verifier.Stream.File.Transfers.withRegistry
#print axioms Gnosis.Verifier.Release.Evidence.lifetime
#print axioms Gnosis.Verifier.Release.Receipt.lifetime
#print axioms Gnosis.Verifier.Stream.Schedule.checkedLifetime
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.Owned.start
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.Owned.vacant
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.Owned.domain
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.Owned.empty
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.Owned.advance
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.Run.owned
#print axioms Gnosis.Verifier.Stream.Decision.reflects
#print axioms Gnosis.Verifier.Stream.Decision.forces
#print axioms Gnosis.Verifier.MemoryWorkflow.Mixed.joint
#print axioms Gnosis.Verifier.MemoryWorkflow.Mixed.sound
#print axioms Gnosis.Verifier.MemoryWorkflow.Mixed.Verified.program
#print axioms Gnosis.Verifier.MemoryWorkflow.Mixed.verify
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.C.search
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.C.missing
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.C.abort
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.C.release_ok
#print axioms Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.C.free
#print axioms Gnosis.Verifier.Stream.Decision.sound
#print axioms Gnosis.Verifier.Stream.Decision.before
#print axioms Gnosis.Verifier.Stream.Scan.Strategy.dispatch
#print axioms Gnosis.Verifier.ApiTheory.Product.interleave
#print axioms Gnosis.Verifier.ApiTheory.Product.projectPath
#print axioms Gnosis.Verifier.ApiTheory.Product.loop
#print axioms Gnosis.Verifier.ApiTheory.Product.Checked.claims
#print axioms Gnosis.Verifier.ApiTheory.Product.Checked.invoked
#print axioms Gnosis.Verifier.ApiTheory.Product.check
#print axioms Gnosis.Verifier.Release.Receipt.artifact
#print axioms Gnosis.Verifier.Release.Receipt.transfers
#print axioms Gnosis.Verifier.Stream.File.Transfers.both
#print axioms Gnosis.Verifier.Stream.Scan.Emitted.filePaths
#print axioms Gnosis.Verifier.Stream.Scan.Emitted.fileFold
#print axioms Gnosis.Verifier.Stream.Scan.Emitted.fileExits
#print axioms Gnosis.Verifier.CliCopy.Emitted.fileExits
#print axioms Gnosis.Verifier.Stream.File.strengthen
#print axioms Gnosis.Verifier.Stream.File.Transfers.claims
#print axioms Gnosis.Verifier.Stream.File.checkedClaims
#print axioms Gnosis.Verifier.Stream.Scan.Emitted.executionClaims
#print axioms Gnosis.Verifier.CliCopy.Emitted.executionClaims
#print axioms Gnosis.Verifier.Stream.Scan.Emitted.transfers
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Holds.conserves
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.progressOfRank
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Holds.noInfinite
#print axioms Gnosis.Verifier.Stream.ProtocolLoop.Holds.maximal
#print axioms Gnosis.Verifier.CliCopy.Emitted.session
#print axioms Gnosis.Verifier.CliCopy.Emitted.transfers
#print axioms Gnosis.Compiler.Machine.Scalar.rendered
#print axioms Gnosis.Compiler.Machine.Blocks.Frames.unpack_bytes
#print axioms Gnosis.Compiler.Machine.Blocks.Frames.decode_pack
#print axioms Gnosis.Compiler.Machine.Blocks.Frames.view_set
#print axioms Gnosis.Compiler.Machine.Blocks.Frames.view_fresh
#print axioms Gnosis.Compiler.Machine.Blocks.Frames.room
#print axioms Gnosis.Compiler.Machine.Blocks.Frames.run_eq
#print axioms Gnosis.Compiler.Machine.Blocks.Frames.execution
#print axioms Gnosis.Verifier.Stream.Lowering.blockExecution
#print axioms Gnosis.Verifier.Stream.Lowering.preserve
#print axioms Gnosis.Verifier.Stream.Lowering.agree_frame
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

#print axioms Gnosis.Verifier.Stream.Scripted.statements
#print axioms Gnosis.Verifier.Stream.Scripted.replay
#print axioms Gnosis.Verifier.Stream.Scripted.trim
#print axioms Gnosis.Verifier.Stream.Statement.Safe.invariant
#print axioms Gnosis.Verifier.Stream.Statement.Safe.bind
#print axioms Gnosis.Verifier.Stream.Statement.Safe.consequence
#print axioms Gnosis.Verifier.Stream.Statement.Safe.service
#print axioms Gnosis.Verifier.Stream.Statement.Safe.observe
#print axioms Gnosis.Verifier.Stream.Statement.Safe.realize
#print axioms Gnosis.Verifier.Stream.Statement.SafeArgs.nil
#print axioms Gnosis.Verifier.Stream.Statement.SafeArgs.cons
#print axioms Gnosis.Verifier.Stream.Statement.SafeExpr.value
#print axioms Gnosis.Verifier.Stream.Statement.SafeExpr.stream
#print axioms Gnosis.Verifier.Stream.Statement.SafeExpr.unary
#print axioms Gnosis.Verifier.Stream.Statement.SafeExpr.binary
#print axioms Gnosis.Verifier.Stream.Statement.SafeStmt.consequence
#print axioms Gnosis.Verifier.Stream.Statement.SafeStmt.seq
#print axioms Gnosis.Verifier.Stream.Statement.SafeStmt.ret
#print axioms Gnosis.Verifier.Stream.Statement.SafeStmt.effect
#print axioms Gnosis.Verifier.Stream.Statement.SafeStmt.discard
#print axioms Gnosis.Verifier.Stream.Statement.SafeStmt.assign
#print axioms Gnosis.Verifier.Stream.Statement.SafeStmt.branch
#print axioms Gnosis.Verifier.Stream.Statement.SafeStmt.binding
#print axioms Gnosis.Verifier.Stream.Statement.SafeStmt.localSlot
#print axioms Gnosis.Verifier.Stream.Statement.SafeStmt.invoke
#print axioms Gnosis.Verifier.Stream.Statement.SafeStmt.loop
#print axioms Gnosis.Verifier.Stream.Statement.SafeStmt.finishes
#print axioms Gnosis.Verifier.Stream.Statement.SafeStmt.withEffects
#print axioms Gnosis.Verifier.Stream.Statement.EntrySafe.arity
#print axioms Gnosis.Verifier.Stream.Statement.EntrySafe.replay
#print axioms Gnosis.Verifier.Stream.Statement.EntrySafe.returned
#print axioms Gnosis.Verifier.Stream.Scripted.receiveFailure
#print axioms Gnosis.Verifier.Stream.Scripted.stopped
#print axioms Gnosis.Verifier.Stream.Statement.EntrySafe.possible
#print axioms Gnosis.Verifier.Stream.Scripted.site
#print axioms Gnosis.Verifier.Stream.Statement.withInt32
#print axioms Gnosis.Verifier.Stream.Statement.Buffers.replyType
#print axioms Gnosis.Verifier.Stream.Statement.Safe.mapInvariant
#print axioms Gnosis.Verifier.Stream.Statement.Request.stateAt
#print axioms Gnosis.Verifier.Stream.Statement.Request.contract
#print axioms Gnosis.Verifier.Stream.Statement.Request.certified
#print axioms Gnosis.Verifier.Stream.Statement.Request.expression
#print axioms Gnosis.Verifier.Stream.Statement.Request.execution
#print axioms Gnosis.Verifier.Stream.Statement.Request.range_intro
#print axioms Gnosis.Verifier.Stream.Statement.Request.inRange
#print axioms Gnosis.Verifier.Stream.Statement.Request.introduce
#print axioms Gnosis.Verifier.Stream.Statement.Request.replay_sound
#print axioms Gnosis.Verifier.Stream.Statement.Request.replay_iff
#print axioms Gnosis.Verifier.Stream.Statement.Request.replay_safe
#print axioms Gnosis.Verifier.Stream.Statement.Prefix.encoded_equal
#print axioms Gnosis.Verifier.Stream.Statement.Request.underReply
#print axioms Gnosis.Verifier.Stream.Statement.Control.stateIs_iff
#print axioms Gnosis.Verifier.Stream.Statement.Control.transfer
#print axioms Gnosis.Verifier.Stream.Statement.Control.Plan.sound
#print axioms Gnosis.Verifier.Stream.Statement.Control.Plan.check_iff
#print axioms Gnosis.Verifier.Stream.Statement.Control.Plan.checked
#print axioms Gnosis.Verifier.Stream.Statement.Control.Plan.entry
#print axioms Gnosis.Verifier.Stream.Statement.Finite.request_safe
#print axioms Gnosis.Verifier.Stream.Statement.Finite.Buffer.covers
#print axioms Gnosis.Verifier.Stream.Statement.Finite.Buffer.larger
#print axioms Gnosis.Verifier.Stream.Statement.Finite.request_iff
#print axioms Gnosis.Verifier.Stream.Statement.Finite.request_sl
#print axioms Gnosis.Verifier.Stream.Statement.Finite.Buffer.exact
#print axioms Gnosis.Verifier.Stream.Statement.Finite.lookup
#print axioms Gnosis.Verifier.Stream.Statement.Finite.expr_safe
#print axioms Gnosis.Verifier.Stream.Statement.Finite.args_safe
#print axioms Gnosis.Verifier.Stream.Statement.Finite.assign
#print axioms Gnosis.Verifier.Stream.Statement.Finite.stmt_safe
#print axioms Gnosis.Verifier.Stream.Statement.Finite.invariant_of
#print axioms Gnosis.Verifier.Stream.Statement.Finite.invariant_iff
#print axioms Gnosis.Verifier.Stream.Statement.Finite.start_iff
#print axioms Gnosis.Verifier.Stream.Statement.Finite.outcomes_iff
#print axioms Gnosis.Verifier.Stream.Statement.Finite.Outline.requires
#print axioms Gnosis.Verifier.Stream.Statement.Finite.guard_safe
#print axioms Gnosis.Verifier.Stream.Statement.Finite.Outline.supported
#print axioms Gnosis.Verifier.Stream.Statement.Finite.entry
#print axioms Gnosis.Verifier.Stream.Statement.Finite.returns
#print axioms Gnosis.Verifier.Stream.Statement.Finite.path_iff
#print axioms Gnosis.Verifier.Stream.Statement.Finite.Scenario.witness
#print axioms Gnosis.Verifier.Stream.BufferSource.Verified.accepts
#print axioms Gnosis.Verifier.Stream.BufferSource.Verified.entry
#print axioms Gnosis.Verifier.Stream.BufferSource.Verified.returns
#print axioms Gnosis.Verifier.Stream.BufferSource.Verified.required
#print axioms Gnosis.Verifier.Stream.BufferSource.Verified.realized
#print axioms Gnosis.Verifier.Stream.BufferSource.Verified.returns_iff
#print axioms Gnosis.Verifier.Stream.BufferSource.Verified.safety
#print axioms Gnosis.Verifier.Stream.BufferSource.Verified.emitted
#print axioms Gnosis.Verifier.Stream.BufferSource.Verified.target
#print axioms Gnosis.Verifier.Stream.Lowering.supportedWordExecution
#print axioms Gnosis.Verifier.Stream.Statement.Request.assemble
#print axioms Gnosis.Verifier.Stream.Statement.Request.possible_iff
#print axioms Gnosis.Verifier.Stream.Statement.Request.transition_iff
#print axioms Gnosis.Verifier.Stream.Statement.Request.compose
#print axioms Gnosis.Verifier.Stream.Statement.Request.specialize
#print axioms Gnosis.Verifier.Stream.Statement.Request.strongest
#print axioms Gnosis.Verifier.Stream.Statement.Request.check_iff
#print axioms Gnosis.Verifier.Stream.Statement.Request.outcomes
#print axioms Gnosis.Verifier.Stream.Statement.Request.checked
#print axioms Gnosis.Verifier.Stream.Statement.Request.stream
#print axioms Gnosis.Verifier.Stream.Statement.Safe.residual
#print axioms Gnosis.Verifier.Stream.Statement.Prefix.path_iff
#print axioms Gnosis.Verifier.Stream.Statement.Prefix.cutoff_iff
#print axioms Gnosis.Verifier.Stream.Statement.Prefix.agreement
#print axioms Gnosis.Verifier.Stream.Statement.Prefix.check_iff
#print axioms Gnosis.Verifier.Stream.Statement.Prefix.identify
#print axioms Gnosis.Verifier.Stream.Statement.Prefix.pending
#print axioms Gnosis.Verifier.Stream.Statement.EntrySafe.inspect
#print axioms Gnosis.Verifier.Stream.Statement.EntrySafe.execution
#print axioms Gnosis.Verifier.Stream.Statement.EntrySafe.prefixSafety
#print axioms Gnosis.Verifier.checkEvidence_sound
#print axioms Gnosis.Verifier.VerifiedExecution.slTrace
#print axioms Gnosis.Verifier.VerifiedExecution.slTrace_iff
#print axioms Gnosis.Verifier.VerifiedExecution.framedTrace

open Lean in
#eval show Lean.CoreM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Gnosis.Verifier.Stream.Scripted.statements,
      ``Gnosis.Verifier.Stream.Scripted.replay,
      ``Gnosis.Verifier.Stream.Scripted.trim,
      ``Gnosis.Verifier.Stream.Statement.Safe.invariant,
      ``Gnosis.Verifier.Stream.Statement.Safe.bind,
      ``Gnosis.Verifier.Stream.Statement.Safe.consequence,
      ``Gnosis.Verifier.Stream.Statement.Safe.service,
      ``Gnosis.Verifier.Stream.Statement.Safe.observe,
      ``Gnosis.Verifier.Stream.Statement.Safe.realize,
      ``Gnosis.Verifier.Stream.Statement.SafeArgs.nil,
      ``Gnosis.Verifier.Stream.Statement.SafeArgs.cons,
      ``Gnosis.Verifier.Stream.Statement.SafeExpr.value,
      ``Gnosis.Verifier.Stream.Statement.SafeExpr.stream,
      ``Gnosis.Verifier.Stream.Statement.SafeExpr.unary,
      ``Gnosis.Verifier.Stream.Statement.SafeExpr.binary,
      ``Gnosis.Verifier.Stream.Statement.SafeStmt.consequence,
      ``Gnosis.Verifier.Stream.Statement.SafeStmt.seq,
      ``Gnosis.Verifier.Stream.Statement.SafeStmt.ret,
      ``Gnosis.Verifier.Stream.Statement.SafeStmt.effect,
      ``Gnosis.Verifier.Stream.Statement.SafeStmt.discard,
      ``Gnosis.Verifier.Stream.Statement.SafeStmt.assign,
      ``Gnosis.Verifier.Stream.Statement.SafeStmt.branch,
      ``Gnosis.Verifier.Stream.Statement.SafeStmt.binding,
      ``Gnosis.Verifier.Stream.Statement.SafeStmt.localSlot,
      ``Gnosis.Verifier.Stream.Statement.SafeStmt.invoke,
      ``Gnosis.Verifier.Stream.Statement.SafeStmt.loop,
      ``Gnosis.Verifier.Stream.Statement.SafeStmt.finishes,
      ``Gnosis.Verifier.Stream.Statement.SafeStmt.withEffects,
      ``Gnosis.Verifier.Stream.Statement.EntrySafe.arity,
      ``Gnosis.Verifier.Stream.Statement.EntrySafe.replay,
      ``Gnosis.Verifier.Stream.Statement.EntrySafe.returned,
      ``Gnosis.Verifier.Stream.Scripted.receiveFailure,
      ``Gnosis.Verifier.Stream.Scripted.stopped,
      ``Gnosis.Verifier.Stream.Statement.EntrySafe.possible,
      ``Gnosis.Verifier.Stream.Scripted.site,
      ``Gnosis.Verifier.Stream.Statement.withInt32,
      ``Gnosis.Verifier.Stream.Statement.Buffers.replyType,
      ``Gnosis.Verifier.Stream.Statement.Safe.mapInvariant,
      ``Gnosis.Verifier.Stream.Statement.Request.stateAt,
      ``Gnosis.Verifier.Stream.Statement.Request.contract,
      ``Gnosis.Verifier.Stream.Statement.Request.certified,
      ``Gnosis.Verifier.Stream.Statement.Request.expression,
      ``Gnosis.Verifier.Stream.Statement.Request.execution,
      ``Gnosis.Verifier.Stream.Statement.Request.range_intro,
      ``Gnosis.Verifier.Stream.Statement.Request.inRange,
      ``Gnosis.Verifier.Stream.Statement.Request.introduce,
      ``Gnosis.Verifier.Stream.Statement.Request.replay_sound,
      ``Gnosis.Verifier.Stream.Statement.Request.replay_iff,
      ``Gnosis.Verifier.Stream.Statement.Request.replay_safe,
      ``Gnosis.Verifier.Stream.Statement.Prefix.encoded_equal,
      ``Gnosis.Verifier.Stream.Statement.Request.underReply,
      ``Gnosis.Verifier.Stream.Statement.Control.stateIs_iff,
      ``Gnosis.Verifier.Stream.Statement.Control.transfer,
      ``Gnosis.Verifier.Stream.Statement.Control.Plan.sound,
      ``Gnosis.Verifier.Stream.Statement.Control.Plan.check_iff,
      ``Gnosis.Verifier.Stream.Statement.Control.Plan.checked,
      ``Gnosis.Verifier.Stream.Statement.Control.Plan.entry,
      ``Gnosis.Verifier.Stream.Statement.Finite.request_safe,
      ``Gnosis.Verifier.Stream.Statement.Finite.Buffer.covers,
      ``Gnosis.Verifier.Stream.Statement.Finite.Buffer.larger,
      ``Gnosis.Verifier.Stream.Statement.Finite.request_iff,
      ``Gnosis.Verifier.Stream.Statement.Finite.request_sl,
      ``Gnosis.Verifier.Stream.Statement.Finite.Buffer.exact,
      ``Gnosis.Verifier.Stream.Statement.Finite.lookup,
      ``Gnosis.Verifier.Stream.Statement.Finite.expr_safe,
      ``Gnosis.Verifier.Stream.Statement.Finite.args_safe,
      ``Gnosis.Verifier.Stream.Statement.Finite.assign,
      ``Gnosis.Verifier.Stream.Statement.Finite.stmt_safe,
      ``Gnosis.Verifier.Stream.Statement.Finite.invariant_of,
      ``Gnosis.Verifier.Stream.Statement.Finite.invariant_iff,
      ``Gnosis.Verifier.Stream.Statement.Finite.start_iff,
      ``Gnosis.Verifier.Stream.Statement.Finite.outcomes_iff,
      ``Gnosis.Verifier.Stream.Statement.Finite.Outline.requires,
      ``Gnosis.Verifier.Stream.Statement.Finite.guard_safe,
      ``Gnosis.Verifier.Stream.Statement.Finite.Outline.supported,
      ``Gnosis.Verifier.Stream.Statement.Finite.entry,
      ``Gnosis.Verifier.Stream.Statement.Finite.returns,
      ``Gnosis.Verifier.Stream.Statement.Finite.path_iff,
      ``Gnosis.Verifier.Stream.Statement.Finite.Scenario.witness,
      ``Gnosis.Verifier.Stream.BufferSource.Verified.accepts,
      ``Gnosis.Verifier.Stream.BufferSource.Verified.entry,
      ``Gnosis.Verifier.Stream.BufferSource.Verified.returns,
      ``Gnosis.Verifier.Stream.BufferSource.Verified.required,
      ``Gnosis.Verifier.Stream.BufferSource.Verified.realized,
      ``Gnosis.Verifier.Stream.BufferSource.Verified.returns_iff,
      ``Gnosis.Verifier.Stream.BufferSource.Verified.safety,
      ``Gnosis.Verifier.Stream.BufferSource.Verified.emitted,
      ``Gnosis.Verifier.Stream.BufferSource.Verified.target,
      ``Gnosis.Verifier.Stream.Lowering.supportedWordExecution,
      ``Gnosis.Verifier.Stream.Statement.Request.assemble,
      ``Gnosis.Verifier.Stream.Statement.Request.possible_iff,
      ``Gnosis.Verifier.Stream.Statement.Request.transition_iff,
      ``Gnosis.Verifier.Stream.Statement.Request.compose,
      ``Gnosis.Verifier.Stream.Statement.Request.specialize,
      ``Gnosis.Verifier.Stream.Statement.Request.strongest,
      ``Gnosis.Verifier.Stream.Statement.Request.check_iff,
      ``Gnosis.Verifier.Stream.Statement.Request.outcomes,
      ``Gnosis.Verifier.Stream.Statement.Request.checked,
      ``Gnosis.Verifier.Stream.Statement.Request.stream,
      ``Gnosis.Verifier.Stream.Statement.Safe.residual,
      ``Gnosis.Verifier.Stream.Statement.Prefix.path_iff,
      ``Gnosis.Verifier.Stream.Statement.Prefix.cutoff_iff,
      ``Gnosis.Verifier.Stream.Statement.Prefix.agreement,
      ``Gnosis.Verifier.Stream.Statement.Prefix.check_iff,
      ``Gnosis.Verifier.Stream.Statement.Prefix.identify,
      ``Gnosis.Verifier.Stream.Statement.Prefix.pending,
      ``Gnosis.Verifier.Stream.Statement.EntrySafe.inspect,
      ``Gnosis.Verifier.Stream.Statement.EntrySafe.execution,
      ``Gnosis.Verifier.Stream.Statement.EntrySafe.prefixSafety,
      ``Gnosis.Verifier.ApiEmbedding.invariantClosed,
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
      ``Gnosis.Verifier.Stream.Statement.accept_iff,
      ``Gnosis.Verifier.Stream.Statement.unary_iff,
      ``Gnosis.Verifier.Stream.Statement.binary_iff,
      ``Gnosis.Verifier.Stream.Statement.Agreement.paths,
      ``Gnosis.Verifier.Stream.Statement.Agreement.exact,
      ``Gnosis.Verifier.Stream.Statement.Agreement.eventual,
      ``Gnosis.Verifier.Stream.Statement.Buffers.agreement,
      ``Gnosis.Verifier.Stream.Statement.Buffers.owned,
      ``Gnosis.Verifier.Stream.Statement.Buffers.fresh,
      ``Gnosis.Verifier.Stream.Statement.Buffers.changes,
      ``Gnosis.Verifier.Stream.Statement.Buffers.noReuse,
      ``Gnosis.Verifier.Stream.Statement.Buffers.noDoubleFree,
      ``Gnosis.Verifier.Stream.Statement.Buffers.exact,
      ``Gnosis.Verifier.Stream.Statement.IO.agreement,
      ``Gnosis.Verifier.Stream.Statement.IO.path,
      ``Gnosis.Verifier.Stream.Statement.IO.Step.replace,
      ``Gnosis.Verifier.Stream.Statement.IO.Step.frame,
      ``Gnosis.Verifier.Stream.Statement.IO.owned,
      ``Gnosis.Verifier.Stream.Statement.IO.exact,
      ``Gnosis.Verifier.Stream.Statement.IO.afterRead,
      ``Gnosis.Verifier.Stream.Statement.IO.sameView,
      ``Gnosis.Verifier.Stream.Statement.IO.noStaleByte,
      ``Gnosis.Verifier.Stream.Statement.IO.noStaleWrite,
      ``Gnosis.Verifier.Stream.Statement.IO.noAccessAfterFree,
      ``Gnosis.Verifier.Stream.Statement.IO.historyAt,
      ``Gnosis.Verifier.Stream.Statement.IO.validByte,
      ``Gnosis.Verifier.Stream.Statement.IO.validWrite,
      ``Gnosis.Verifier.Stream.Statement.IO.noByteAfterFree,
      ``Gnosis.Verifier.Stream.Statement.IO.Ready.fill,
      ``Gnosis.Verifier.Stream.Scan.Reads.coverCanonical,
      ``Gnosis.Verifier.Stream.Scan.Reads.replay,
      ``Gnosis.Verifier.Stream.Scan.Verified.transfers,
      ``Gnosis.Verifier.Stream.Copy.Buffer.agreement,
      ``Gnosis.Verifier.Stream.Copy.Buffer.exact,
      ``Gnosis.Verifier.Stream.Copy.Buffer.replay,
      ``Gnosis.Verifier.Stream.Copy.Copied.transfers,
      ``Gnosis.Verifier.Stream.Copy.VerifiedContract.transfers,
      ``Gnosis.Verifier.Stream.Copy.VerifiedContract.stdinTransfers,
      ``Gnosis.Verifier.Stream.Copy.VerifiedContract.fileTransfers,
      ``Gnosis.Verifier.CliCopy.Checked.transfers,
      ``Gnosis.Verifier.Stream.Copy.Buffer.preserves,
      ``Gnosis.Verifier.Stream.Copy.Buffer.success,
      ``Gnosis.Verifier.Stream.Scan.Reads.observed,
      ``Gnosis.Verifier.Stream.Scan.Reads.reflect,
      ``Gnosis.Verifier.Stream.Copy.Buffer.possible,
      ``Gnosis.Verifier.Stream.Scan.Reads.possible,
      ``Gnosis.Verifier.Stream.Copy.Buffer.pathLayout,
      ``Gnosis.Verifier.Stream.Copy.Buffer.released,
      ``Gnosis.Verifier.Stream.Copy.Buffer.guarantee,
      ``Gnosis.Verifier.Stream.Statement.Argv.value_int,
      ``Gnosis.Verifier.Stream.Statement.Argv.value_present,
      ``Gnosis.Verifier.Stream.Statement.Argv.valid,
      ``Gnosis.Verifier.Stream.Statement.Argv.missing,
      ``Gnosis.Verifier.Stream.Statement.Argv.agreement,
      ``Gnosis.Verifier.Stream.Statement.Argv.allowed,
      ``Gnosis.Verifier.Stream.Statement.Argv.exact,
      ``Gnosis.Verifier.Stream.Statement.Argv.consumed,
      ``Gnosis.Verifier.Stream.Statement.Argv.eventual,
      ``Gnosis.Verifier.Stream.Statement.Argv.probes_checked,
      ``Gnosis.Verifier.Stream.Statement.Argv.observed,
      ``Gnosis.Verifier.Stream.Statement.Argv.branch,
      ``Gnosis.Verifier.Stream.Statement.Argv.matchRuns,
      ``Gnosis.Verifier.Stream.Statement.Argv.compare,
      ``Gnosis.Verifier.Cli.launch_at,
      ``Gnosis.Verifier.Cli.launch_iff,
      ``Gnosis.Verifier.Cli.shifted,
      ``Gnosis.Verifier.Cli.selectSuffix,
      ``Gnosis.Verifier.Cli.Invocation.handoff,
      ``Gnosis.Verifier.Cli.Verified.handoff,
      ``Gnosis.Verifier.Cli.Selector.accepts_iff,
      ``Gnosis.Verifier.Cli.Lookup.ready_iff,
      ``Gnosis.Verifier.Cli.Lookup.specialized,
      ``Gnosis.Verifier.Cli.Lookup.first,
      ``Gnosis.Verifier.Cli.Lookup.longTest,
      ``Gnosis.Verifier.Cli.Lookup.longLookup,
      ``Gnosis.Verifier.Cli.Lookup.longRun,
      ``Gnosis.Verifier.Cli.Lookup.shortTest,
      ``Gnosis.Verifier.Cli.Lookup.shortLookup,
      ``Gnosis.Verifier.Cli.Lookup.longClassify,
      ``Gnosis.Verifier.Cli.Lookup.route_spec,
      ``Gnosis.Verifier.Cli.Lookup.cluster,
      ``Gnosis.Verifier.Cli.Lookup.shortClassify,
      ``Gnosis.Verifier.Cli.Lookup.codes,
      ``Gnosis.Verifier.Cli.Selector.Evidence.checked,
      ``Gnosis.Verifier.Cli.Selector.Evidence.handoff,
      ``Gnosis.Verifier.Cli.Selector.SourceRun.execution,
      ``Gnosis.Verifier.Cli.Selector.Evidence.targets,
      ``Gnosis.Verifier.Cli.Selector.determined,
      ``Gnosis.Verifier.Cli.Selector.Evidence.unique,
      ``Gnosis.Verifier.Cli.Selector.check,
      ``Gnosis.Verifier.Cli.Selector.certify,
      ``Gnosis.Verifier.CliCopy.Checked.invocation,
      ``Gnosis.Verifier.Cli.Selector.afterStop,
      ``Gnosis.Verifier.Cli.Selector.stopIndex,
      ``Gnosis.Verifier.Cli.Selector.sameReads,
      ``Gnosis.Verifier.Cli.Selector.SourceRun.changeArguments,
      ``Gnosis.Verifier.Cli.Selector.replace,
      ``Gnosis.Verifier.CliCopy.Invocation.replace,
      ``Gnosis.Verifier.CliCopy.Invocation.allOperands,
      ``Gnosis.Verifier.CliCopy.Invocation.generalize,
      ``Gnosis.Verifier.Stream.Copy.Session.openOrder,
      ``Gnosis.Verifier.Stream.Copy.Session.operands,
      ``Gnosis.Verifier.Stream.Statement.callFrame_values,
      ``Gnosis.Verifier.Stream.Statement.invokeAt,
      ``Gnosis.Verifier.Stream.Lowering.supportedStatement,
      ``Gnosis.Verifier.Stream.Lowering.supportedExecution,
      ``Gnosis.Verifier.Stream.Copy.TargetRun.ofExecution,
      ``Gnosis.Verifier.Cli.Driver.agreement,
      ``Gnosis.Verifier.Cli.Driver.permits_iff,
      ``Gnosis.Verifier.Cli.Driver.safe,
      ``Gnosis.Verifier.Cli.Driver.selection,
      ``Gnosis.Verifier.Cli.Driver.selection_iff,
      ``Gnosis.Verifier.Cli.Driver.rejection,
      ``Gnosis.Verifier.Cli.Driver.check,
      ``Gnosis.Verifier.Cli.Driver.Linked.execution,
      ``Gnosis.Verifier.CliCopy.Checked.throughMain,
      ``Gnosis.Verifier.CliCopy.Checked.operands,
      ``Gnosis.Verifier.Stream.Statement.read,
      ``Gnosis.Verifier.Stream.Statement.write,
      ``Gnosis.Verifier.Stream.Statement.decodeExpr,
      ``Gnosis.Verifier.Stream.Statement.encodeExpr,
      ``Gnosis.Verifier.Stream.Statement.sound,
      ``Gnosis.Verifier.Stream.Statement.complete,
      ``Gnosis.Verifier.Stream.Statement.exact,
      ``Gnosis.Verifier.Stream.Statement.fuel,
      ``Gnosis.Verifier.Stream.Statement.bounded,
      ``Gnosis.Verifier.Stream.Statement.atFuel,
      ``Gnosis.Verifier.Stream.Statement.eventual,
      ``Gnosis.Verifier.Stream.Statement.unique,
      ``Gnosis.Verifier.Stream.Statement.failure,
      ``Gnosis.Verifier.Stream.Statement.entry_iff,
      ``Gnosis.Verifier.Stream.Fragment.supported,
      ``Gnosis.Verifier.Stream.Runs.statement,
      ``Gnosis.Verifier.Stream.Copy.SupportedEntry.returns,
      ``Gnosis.Verifier.Stream.Copy.Emitted.statementAgreement,
      ``Gnosis.Verifier.CliCopy.Checked.controller,
      ``Gnosis.Verifier.Stream.Statement.expression_iff,
      ``Gnosis.Verifier.Stream.Statement.arguments_iff,
      ``Gnosis.Verifier.Stream.Statement.accepts_iff,
      ``Gnosis.Verifier.Stream.Statement.covers_iff,
      ``Gnosis.Verifier.Stream.Statement.coveredEntry,
      ``Gnosis.Verifier.Stream.Scan.Verified.correspondence,
      ``Gnosis.Verifier.CliCopy.Checked.correspondence,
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
      ``Gnosis.Language.Cli.installed,
      ``Gnosis.Verifier.Cli.replay_sound,
      ``Gnosis.Verifier.Cli.Verified.case_ok,
      ``Gnosis.Verifier.Cli.Verified.guarantee,
      ``Gnosis.Verifier.Cli.Verified.allReturns,
      ``Gnosis.Verifier.Cli.Parsed.complete,
      ``Gnosis.Verifier.Cli.sound,
      ``Gnosis.Verifier.Cli.Parsed.accounting,
      ``Gnosis.Verifier.Cli.known_classification,
      ``Gnosis.Verifier.Cli.Parsed.declared,
      ``Gnosis.Verifier.Cli.Verified.policy_eq,
      ``Gnosis.Verifier.Cli.Verified.parse_iff,
      ``Gnosis.Verifier.Cli.Verified.accounting,
      ``Gnosis.Verifier.Stream.EntryCase.realize,
      ``Gnosis.Verifier.Stream.EntryCase.Checked.required,
      ``Gnosis.Prover.Reasoning.interpretation,
      ``Gnosis.Prover.Reasoning.Ground.discharge,
      ``Gnosis.Prover.Reasoning.Ground.Certified.sound,
      ``Gnosis.Prover.Reasoning.Ground.projectAtoms,
      ``Gnosis.Prover.Reasoning.Ground.checkPair,
      ``Gnosis.Prover.Reasoning.Ground.Certified.paired,
      ``Gnosis.Prover.Reasoning.Ground.positive_witness,
      ``Gnosis.Prover.Reasoning.Ground.Certified.witness,
      ``Gnosis.Verifier.Stream.EntryCase.Realized.prefixes,
      ``Gnosis.Verifier.Stream.EntryCase.Inputs.matches_sample,
      ``Gnosis.Verifier.Stream.EntryCase.Inputs.agree,
      ``Gnosis.Verifier.Stream.EntryCase.Inputs.valid,
      ``Gnosis.Verifier.Stream.EntryCase.Checked.conclusions,
      ``Gnosis.Verifier.Stream.EntryCase.exactScript,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Result.append,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Result.exact,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Result.word,
      ``Gnosis.Verifier.Stream.ProtocolLoop.counter_val,
      ``Gnosis.Verifier.Stream.ProtocolLoop.balance,
      ``Gnosis.Verifier.Stream.ProtocolLoop.pathBalance,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Balance.add,
      ``Gnosis.Verifier.Stream.ProtocolLoop.totals_append,
      ``Gnosis.Verifier.Stream.ProtocolLoop.shift,
      ``Gnosis.Verifier.Stream.ProtocolLoop.zero,
      ``Gnosis.Verifier.Stream.ProtocolLoop.checkWord,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Preserves.thenStep,
      ``Gnosis.Verifier.Stream.ProtocolLoop.transition,
      ``Gnosis.Verifier.Stream.ProtocolLoop.clean,
      ``Gnosis.Verifier.Stream.Helpers.liveRelease,
      ``Gnosis.Verifier.Stream.Helpers.releaseEffect,
      ``Gnosis.Verifier.Stream.Helpers.Frame.nil,
      ``Gnosis.Verifier.Stream.Helpers.Frame.drop,
      ``Gnosis.Verifier.Stream.Helpers.Frame.sequence,
      ``Gnosis.Verifier.Stream.Helpers.projection,
      ``Gnosis.Verifier.Stream.Helpers.events_calls,
      ``Gnosis.Verifier.Stream.Helpers.coverage,
      ``Gnosis.Verifier.Stream.Helpers.output,
      ``Gnosis.Verifier.Stream.Helpers.Delta.trans,
      ``Gnosis.Verifier.Stream.Helpers.Frame.append,
      ``Gnosis.Verifier.Stream.Helpers.retained,
      ``Gnosis.Verifier.Stream.Helpers.retain_subset,
      ``Gnosis.Verifier.Stream.Helpers.Frame.extend,
      ``Gnosis.Verifier.Stream.Helpers.remaining_subset,
      ``Gnosis.Verifier.Stream.Helpers.Linked.frame,
      ``Gnosis.Verifier.Stream.Helpers.checkChain,
      ``Gnosis.Verifier.Stream.Helpers.Linked.atCalls,
      ``Gnosis.Verifier.Stream.ProtocolLoop.markers_calls,
      ``Gnosis.Verifier.Stream.Pool.plain,
      ``Gnosis.Verifier.Stream.Pool.withoutReads,
      ``Gnosis.Verifier.Stream.Pool.ready,
      ``Gnosis.Verifier.Stream.Pool.deliver,
      ``Gnosis.Verifier.Stream.Pool.effect,
      ``Gnosis.Verifier.Stream.Pool.effects,
      ``Gnosis.Verifier.Stream.Pool.Visible.slice,
      ``Gnosis.Verifier.Stream.Pool.Visible.load,
      ``Gnosis.Verifier.Stream.Pool.Visible.keep,
      ``Gnosis.Verifier.Stream.Pool.ReadEffect.visible,
      ``Gnosis.Verifier.Stream.Pool.Tracks.step,
      ``Gnosis.Verifier.Stream.Pool.Tracks.path,
      ``Gnosis.Verifier.Stream.Pool.Tracks.weaken,
      ``Gnosis.Verifier.Stream.Pool.Tracks.range,
      ``Gnosis.Verifier.Stream.Pool.send,
      ``Gnosis.Verifier.Stream.Pool.accesses,
      ``Gnosis.Verifier.Stream.Pool.noLive,
      ``Gnosis.Verifier.Stream.ByteFlow.lift,
      ``Gnosis.Verifier.Stream.ByteFlow.erase,
      ``Gnosis.Verifier.Stream.ByteFlow.transfer,
      ``Gnosis.Verifier.Stream.ByteFlow.Rule.append,
      ``Gnosis.Verifier.Stream.ByteFlow.Rule.endClear,
      ``Gnosis.Verifier.Stream.ByteFlow.Rule.single,
      ``Gnosis.Verifier.Stream.ByteFlow.silent,
      ``Gnosis.Verifier.Stream.ByteFlow.read,
      ``Gnosis.Verifier.Stream.ByteFlow.advance,
      ``Gnosis.Verifier.Stream.ByteFlow.write,
      ``Gnosis.Verifier.Stream.ByteFlow.offer,
      ``Gnosis.Verifier.Stream.ByteFlow.check,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Observation.memory,
      ``Gnosis.Verifier.Stream.ProtocolLoop.expansion,
      ``Gnosis.Verifier.Stream.ProtocolLoop.windowEdge,
      ``Gnosis.Verifier.Stream.ProtocolLoop.windowShape,
      ``Gnosis.Verifier.Stream.ProtocolLoop.replayWindows,
      ``Gnosis.Verifier.Stream.ProtocolLoop.checkWindows,
      ``Gnosis.Verifier.Stream.ProtocolLoop.flowPath,
      ``Gnosis.Verifier.Stream.ProtocolLoop.flow,
      ``Gnosis.Verifier.Stream.WindowAdapter.source,
      ``Gnosis.Verifier.Stream.WindowAdapter.inputCheck,
      ``Gnosis.Verifier.Stream.WindowAdapter.loadCheck,
      ``Gnosis.Verifier.Stream.WindowAdapter.outputCheck,
      ``Gnosis.Verifier.Stream.WindowAdapter.Matches.slice,
      ``Gnosis.Verifier.Stream.WindowAdapter.Matches.get,
      ``Gnosis.Verifier.Stream.WindowAdapter.loadAgreement,
      ``Gnosis.Verifier.Stream.WindowAdapter.sendAgreement,
      ``Gnosis.Verifier.Stream.WindowAdapter.receiveAgreement,
      ``Gnosis.Verifier.Stream.WindowAdapter.receiveSound,
      ``Gnosis.Verifier.Stream.WindowAdapter.initial,
      ``Gnosis.Verifier.Stream.WindowAdapter.Represents.get,
      ``Gnosis.Verifier.Stream.WindowAdapter.Represents.existsBlock,
      ``Gnosis.Verifier.Stream.WindowAdapter.Slot.keep,
      ``Gnosis.Verifier.Stream.WindowAdapter.Represents.grow,
      ``Gnosis.Verifier.Stream.WindowAdapter.Represents.free,
      ``Gnosis.Verifier.Stream.WindowAdapter.Represents.fill,
      ``Gnosis.Verifier.Stream.WindowAdapter.Represents.sent,
      ``Gnosis.Verifier.Stream.WindowAdapter.simulate,
      ``Gnosis.Verifier.Stream.WindowAdapter.forward,
      ``Gnosis.Verifier.Stream.WindowAdapter.reproduce,
      ``Gnosis.Verifier.Stream.WindowAdapter.backward,
      ``Gnosis.Verifier.Stream.WindowAdapter.replay,
      ``Gnosis.Verifier.Stream.WindowAdapter.refinement,
      ``Gnosis.Verifier.Stream.Executions.replayed,
      ``Gnosis.Verifier.Stream.Helpers.lengthAt,
      ``Gnosis.Verifier.Stream.Helpers.ChangeSet.fits,
      ``Gnosis.Verifier.Stream.Helpers.Updates.pure,
      ``Gnosis.Verifier.Stream.Helpers.ChangeSet.thenStep,
      ``Gnosis.Verifier.Stream.Helpers.Updates.append,
      ``Gnosis.Verifier.Stream.Helpers.Updates.read,
      ``Gnosis.Verifier.Stream.Helpers.checkEffects,
      ``Gnosis.Verifier.Stream.Helpers.Footprint.meaning,
      ``Gnosis.Verifier.Stream.Helpers.Footprint.extend,
      ``Gnosis.Verifier.Stream.Helpers.Footprint.append,
      ``Gnosis.Verifier.Stream.Helpers.checkFrame,
      ``Gnosis.Verifier.Stream.Helpers.memory_iff,
      ``Gnosis.Verifier.Stream.Helpers.Frame.preserved,
      ``Gnosis.Verifier.Stream.Helpers.verify,
      ``Gnosis.Verifier.Stream.Helpers.exported,
      ``Gnosis.Verifier.Stream.Helpers.rules,
      ``Gnosis.Verifier.Stream.Helpers.Holds.meaning,
      ``Gnosis.Verifier.Stream.Pool.live,
      ``Gnosis.Verifier.Stream.Pool.Follows.append,
      ``Gnosis.Verifier.Stream.Pool.Follows.reuse,
      ``Gnosis.Verifier.Stream.Pool.check,
      ``Gnosis.Verifier.Stream.Pool.clean,
      ``Gnosis.Verifier.Stream.Pool.Reply.included,
      ``Gnosis.Verifier.Stream.Pool.checkReplies,
      ``Gnosis.Verifier.Stream.Pool.outputValid,
      ``Gnosis.Verifier.Stream.ProtocolLoop.poolPath,
      ``Gnosis.Verifier.Stream.ProtocolLoop.poolOutput,
      ``Gnosis.Verifier.Stream.ProtocolLoop.frameEdge,
      ``Gnosis.Verifier.Stream.ProtocolLoop.poolSafety,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Holds.service,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Holds.framed,
      ``Gnosis.Verifier.Stream.Executions.Verified.helperContracts,
      ``Gnosis.Verifier.Stream.ProtocolLoop.pathResource,
      ``Gnosis.Verifier.Stream.ProtocolLoop.lifetime,
      ``Gnosis.Verifier.Stream.ProtocolLoop.iterations,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Holds.prefixes,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Holds.join,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Holds.answers,
      ``Gnosis.Verifier.Stream.ProtocolLoop.valid,
      ``Gnosis.Verifier.Stream.ProtocolLoop.checkEdge,
      ``Gnosis.Verifier.Stream.ProtocolLoop.sound,
      ``Gnosis.Verifier.Stream.ProtocolLoop.check,
      ``Gnosis.Verifier.Stream.ProtocolLoop.certify,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Certified.composition,
      ``Gnosis.Prover.Reasoning.LoopRule.apply,
      ``Gnosis.Prover.Reasoning.Replayed.portable,
      ``Gnosis.Prover.Reasoning.Ground.Established.supportAt,
      ``Gnosis.Prover.Reasoning.Ground.Receipt.soundAt,
      ``Gnosis.Prover.Reasoning.Ground.Established.support,
      ``Gnosis.Prover.Reasoning.Ground.Receipt.sound,
      ``Gnosis.Prover.Reasoning.Ground.checkPacket,
      ``Gnosis.Prover.Reasoning.Ground.demanded,
      ``Gnosis.Prover.Reasoning.Ground.Required.holds,
      ``Gnosis.Prover.Reasoning.Ground.requireFact,
      ``Gnosis.Prover.Reasoning.Ground.Receipt.extend,
      ``Gnosis.Prover.Reasoning.Ground.Established.combine,
      ``Gnosis.Prover.Reasoning.Ground.Receipt.combine,
      ``Gnosis.Prover.Reasoning.Ground.Trees.transfer,
      ``Gnosis.Prover.Reasoning.Ground.Trees.exactClaims,
      ``Gnosis.Prover.Reasoning.Ground.Item.standalone,
      ``Gnosis.Prover.Reasoning.Ground.Certified.trees,
      ``Gnosis.Prover.Reasoning.Ground.Certified.output,
      ``Gnosis.Prover.Reasoning.LoopRule.check,
      ``Gnosis.Verifier.Stream.Executions.Verified.loopClaims,
      ``Gnosis.Verifier.Stream.Executions.Verified.conclusions,
      ``Gnosis.Verifier.Stream.Executions.Verified.realized,
      ``Gnosis.Verifier.Stream.Executions.Verified.emitted,
      ``Gnosis.Prover.Reasoning.solve_sound,
      ``Gnosis.Prover.Reasoning.Checked.declared,
      ``Gnosis.Prover.Reasoning.Form.fill_sub,
      ``Gnosis.Prover.Reasoning.Replayed.sound,
      ``Gnosis.Prover.Reasoning.Checked.use,
      ``Gnosis.Verifier.LinkProof.Checked.selectionRule,
      ``Gnosis.Verifier.LinkProof.Checked.runRule,
      ``Gnosis.Verifier.LinkProof.Checked.parsingRule,
      ``Gnosis.Verifier.Cli.OptionCode.longRuns,
      ``Gnosis.Verifier.Cli.OptionCode.shortRuns,
      ``Gnosis.Verifier.Cli.OptionCode.classifyAt,
      ``Gnosis.Verifier.Cli.OptionCode.classified,
      ``Gnosis.Verifier.Cli.OptionCode.reactRuns,
      ``Gnosis.Verifier.Cli.OptionCode.iteration,
      ``Gnosis.Verifier.Cli.OptionCode.parseLoop,
      ``Gnosis.Verifier.Cli.OptionCode.Linked.parsed,
      ``Gnosis.Verifier.Cli.OptionCode.Linked.parse,
      ``Gnosis.Verifier.Cli.OptionCode.frame,
      ``Gnosis.Verifier.Cli.OptionCode.projects,
      ``Gnosis.Verifier.Cli.OptionCode.checkFirst,
      ``Gnosis.Verifier.CliCopy.Checked.select,
      ``Gnosis.Verifier.CliCopy.Checked.successful,
      ``Gnosis.Verifier.Stream.Scan.Verified.parsing,
      ``Gnosis.Verifier.Stream.Symbolic.signed_test,
      ``Gnosis.Verifier.Stream.Symbolic.positive,
      ``Gnosis.Verifier.Stream.Symbolic.Term.typed,
      ``Gnosis.Verifier.Stream.Symbolic.lookup,
      ``Gnosis.Verifier.Stream.Symbolic.store,
      ``Gnosis.Verifier.Stream.Symbolic.meets,
      ``Gnosis.Verifier.Stream.Symbolic.calculate,
      ``Gnosis.Verifier.Stream.Symbolic.derive,
      ``Gnosis.Verifier.Stream.Symbolic.check,
      ``Gnosis.Verifier.Stream.Symbolic.exhaustive,
      ``Gnosis.Verifier.Stream.Statement.IO.stepLayout,
      ``Gnosis.Verifier.Stream.Statement.IO.pathLayout,
      ``Gnosis.Verifier.Stream.Statement.IO.clean,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.transfer_iff,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.check,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.Safe.replay,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.Safe.observed,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.Safe.accounted,
      ``Gnosis.Verifier.Stream.OutputTrace.decimal_nonempty,
      ``Gnosis.Verifier.Stream.OutputTrace.Send.exact,
      ``Gnosis.Verifier.Stream.OutputTrace.Path.exact,
      ``Gnosis.Verifier.Stream.OutputTrace.Path.complete,
      ``Gnosis.Verifier.Stream.OutputTrace.Valid.possible,
      ``Gnosis.Verifier.Stream.OutputTrace.Valid.guarantee,
      ``Gnosis.Verifier.Stream.OutputTrace.encode_inj,
      ``Gnosis.Verifier.Stream.OutputTrace.decode,
      ``Gnosis.Verifier.Stream.OutputTrace.agreement,
      ``Gnosis.Verifier.Stream.ServiceTrace.access,
      ``Gnosis.Verifier.Stream.ServiceTrace.buffer,
      ``Gnosis.Verifier.Stream.ServiceTrace.complete,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.Safe.routed,
      ``Gnosis.Verifier.Stream.Symbolic.Charge.test,
      ``Gnosis.Verifier.Stream.Symbolic.Charge.bound,
      ``Gnosis.Verifier.Stream.Symbolic.Charge.positive,
      ``Gnosis.Verifier.Stream.Scan.Fold.offer_eq,
      ``Gnosis.Verifier.Stream.Scan.Fold.render_eq,
      ``Gnosis.Verifier.Stream.Scan.Fold.observe_eq,
      ``Gnosis.Verifier.Stream.Scan.Fold.expected_eq,
      ``Gnosis.Verifier.Cli.Rejected.none,
      ``Gnosis.Verifier.Cli.outcomes,
      ``Gnosis.Verifier.Cli.OptionCode.rejectRuns,
      ``Gnosis.Verifier.Cli.OptionCode.refused,
      ``Gnosis.Verifier.Cli.OptionCode.rejectLoop,
      ``Gnosis.Verifier.Stream.Quote.valid,
      ``Gnosis.Verifier.Cli.OptionCode.Exit.Message.sanitized,
      ``Gnosis.Verifier.Cli.OptionCode.Exit.Message.services,
      ``Gnosis.Verifier.Cli.OptionCode.Exit.Message.concrete,
      ``Gnosis.Verifier.Cli.OptionCode.Exit.returns,
      ``Gnosis.Verifier.Cli.OptionCode.Exit.sound,
      ``Gnosis.Verifier.Cli.OptionCode.Exit.Guarantee.total,
      ``Gnosis.Verifier.Stream.Exits.oracle,
      ``Gnosis.Verifier.Stream.Scan.Emitted.exitClaims,
      ``Gnosis.Verifier.Cli.OptionCode.Projection.total,
      ``Gnosis.Verifier.Cli.OptionCode.Projection.values,
      ``Gnosis.Verifier.Cli.OptionCode.Projection.branch,
      ``Gnosis.Verifier.Cli.OptionCode.Projection.check,
      ``Gnosis.Verifier.Cli.OptionCode.Projection.reached,
      ``Gnosis.Verifier.Cli.OptionCode.Projection.Slots.read,
      ``Gnosis.Verifier.Cli.OptionCode.Tree.Located.operands,
      ``Gnosis.Verifier.Stream.Symbolic.Silent.replay,
      ``Gnosis.Verifier.Stream.Symbolic.Silent.Checked.continue,
      ``Gnosis.Verifier.Cli.OptionCode.Tree.Located.probe,
      ``Gnosis.Verifier.Cli.OptionCode.Tree.Located.continue,
      ``Gnosis.Verifier.Cli.OptionCode.Tree.Arrived.wrap,
      ``Gnosis.Verifier.Cli.OptionCode.Tree.Early.excludes,
      ``Gnosis.Verifier.Stream.Exits.Outcomes.admitted,
      ``Gnosis.Verifier.Stream.Commands.Verified.arrival,
      ``Gnosis.Verifier.Cli.OptionCode.Tree.leaf,
      ``Gnosis.Verifier.Cli.OptionCode.Tree.Gate.step,
      ``Gnosis.Verifier.Cli.OptionCode.Tree.branches,
      ``Gnosis.Verifier.Cli.OptionCode.Tree.group,
      ``Gnosis.Verifier.Cli.OptionCode.Tree.checkNode,
      ``Gnosis.Verifier.Cli.OptionCode.Tree.total,
      ``Gnosis.Verifier.Stream.Exits.direct,
      ``Gnosis.Verifier.Stream.Exits.resume,
      ``Gnosis.Verifier.Stream.Exits.via,
      ``Gnosis.Verifier.CliCopy.Emitted.exitClaims,
      ``Gnosis.Verifier.Stream.Commands.verify,
      ``Gnosis.Verifier.Stream.Commands.Verified.emitted,
      ``Gnosis.Verifier.Stream.Scan.Fold.cover,
      ``Gnosis.Verifier.Stream.Symbolic.change,
      ``Gnosis.Verifier.Stream.Symbolic.Chain.loop,
      ``Gnosis.Verifier.Stream.Echo.valid,
      ``Gnosis.Verifier.Stream.Scan.block_valid,
      ``Gnosis.Verifier.Stream.ServiceTrace.compose,
      ``Gnosis.Verifier.Stream.Scan.Fold.visitsExist,
      ``Gnosis.Verifier.Stream.Scan.Fold.edgeRun,
      ``Gnosis.Verifier.Stream.Scan.Fold.chain,
      ``Gnosis.Verifier.Stream.Scan.Fold.iterate,
      ``Gnosis.Verifier.Stream.Scan.Fold.entry,
      ``Gnosis.Verifier.Stream.Scan.Fold.piece,
      ``Gnosis.Verifier.Stream.Scan.Fold.release,
      ``Gnosis.Verifier.Stream.Scan.Fold.replayRecord,
      ``Gnosis.Verifier.Stream.Scan.Fold.resources,
      ``Gnosis.Verifier.Stream.Scan.Fold.probesOK,
      ``Gnosis.Verifier.Stream.Scan.Fold.accessRun,
      ``Gnosis.Verifier.Stream.Scan.Fold.protocol,
      ``Gnosis.Verifier.Stream.Scan.Fold.services,
      ``Gnosis.Verifier.Stream.Scan.Fold.bound,
      ``Gnosis.Verifier.Stream.Scan.Fold.sums,
      ``Gnosis.Verifier.Stream.Scan.Fold.accounting,
      ``Gnosis.Verifier.Stream.Scan.Fold.oracle,
      ``Gnosis.Verifier.Stream.Scan.Fold.check,
      ``Gnosis.Verifier.Stream.Scan.Emitted.foldClaims,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.Safe.output,
      ``Gnosis.Verifier.Cli.OptionCode.Paths.length_case,
      ``Gnosis.Verifier.Cli.OptionCode.Paths.present,
      ``Gnosis.Verifier.Cli.OptionCode.Paths.assumptions,
      ``Gnosis.Verifier.Cli.OptionCode.Paths.independent,
      ``Gnosis.Verifier.Cli.OptionCode.Paths.resume,
      ``Gnosis.Verifier.Cli.OptionCode.Paths.firstByte,
      ``Gnosis.Verifier.Cli.OptionCode.Paths.valid,
      ``Gnosis.Verifier.Cli.OptionCode.Paths.inhabit,
      ``Gnosis.Verifier.Stream.Scan.Reads.preserve,
      ``Gnosis.Verifier.Stream.Scan.Reads.segment,
      ``Gnosis.Verifier.Stream.Scan.Reads.changeFrame,
      ``Gnosis.Verifier.Stream.Scan.summary_valid,
      ``Gnosis.Verifier.Stream.Scan.Paths.cases_sound,
      ``Gnosis.Verifier.Stream.Scan.Paths.realized,
      ``Gnosis.Verifier.Stream.Scan.Paths.Checked.conclusions,
      ``Gnosis.Verifier.Stream.Scan.Emitted.pathClaims,
      ``Gnosis.Verifier.Cli.Grammar.agreement,
      ``Gnosis.Verifier.Cli.Grammar.reviewed_iff,
      ``Gnosis.Verifier.Stream.Scan.Verified.arguments,
      ``Gnosis.Verifier.Cli.Verified.invoke_iff,
      ``Gnosis.Verifier.Cli.Invocation.accounting,
      ``Gnosis.Verifier.Cli.Verified.linked,
      ``Gnosis.Verifier.Cli.Verified.emitted,
      ``Gnosis.Verifier.CliCopy.Checked.guarantee,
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
      ``Gnosis.Compiler.Machine.Below.trans,
      ``Gnosis.Compiler.Machine.Below.complete,
      ``Gnosis.Compiler.Machine.Below.plays,
      ``Gnosis.Compiler.Machine.Blocks.expression,
      ``Gnosis.Compiler.Machine.Blocks.operands,
      ``Gnosis.Compiler.Machine.Blocks.layout_length,
      ``Gnosis.Compiler.Machine.Blocks.execute_mono,
      ``Gnosis.Compiler.Machine.Blocks.emit_ordered,
      ``Gnosis.Compiler.Machine.Blocks.layout_valid,
      ``Gnosis.Compiler.Machine.Blocks.wellFormed,
      ``Gnosis.Compiler.Machine.Blocks.simulation,
      ``Gnosis.Compiler.Machine.Blocks.statement,
      ``Gnosis.Compiler.Machine.Blocks.execution,
      ``Gnosis.Compiler.Machine.Named.Flat.safe,
      ``Gnosis.Compiler.Machine.Named.Flat.Safe.resolve,
      ``Gnosis.Compiler.Machine.Named.Flat.disjoint,
      ``Gnosis.Compiler.Machine.Named.Flat.printed,
      ``Gnosis.Compiler.Machine.Named.Flat.Safe.jump,
      ``Gnosis.Compiler.Machine.Named.Flat.Storage.initial,
      ``Gnosis.Compiler.Machine.Named.Flat.Storage.load,
      ``Gnosis.Compiler.Machine.Named.Flat.Storage.assign,
      ``Gnosis.Compiler.Machine.Named.Flat.localRead,
      ``Gnosis.Compiler.Machine.Named.Flat.evalLine,
      ``Gnosis.Compiler.Machine.Named.Flat.resolve,
      ``Gnosis.Compiler.Machine.Named.Flat.jump,
      ``Gnosis.Compiler.Machine.Named.Flat.chunk,
      ``Gnosis.Compiler.Machine.Named.Flat.branch,
      ``Gnosis.Compiler.Machine.Named.Flat.conditional,
      ``Gnosis.Compiler.Machine.Named.Flat.loop,
      ``Gnosis.Compiler.Machine.Named.Flat.returning,
      ``Gnosis.Compiler.Machine.Named.Flat.addressOf,
      ``Gnosis.Compiler.Machine.Named.Flat.storeChunk,
      ``Gnosis.Compiler.Machine.Named.Flat.adjacent,
      ``Gnosis.Compiler.Machine.Named.Flat.invoke,
      ``Gnosis.Compiler.Machine.Named.Flat.setupCorrect,
      ``Gnosis.Compiler.Machine.Named.Flat.enter,
      ``Gnosis.Compiler.Machine.Named.Flat.startFrame,
      ``Gnosis.Compiler.Machine.Named.Flat.callReturn,
      ``Gnosis.Compiler.Machine.Named.safeImage,
      ``Gnosis.Compiler.Machine.Named.Flat.setupLength,
      ``Gnosis.Compiler.Machine.Named.Flat.enterFrame,
      ``Gnosis.Compiler.Machine.Named.Flat.chunkEval,
      ``Gnosis.Compiler.Machine.Named.Flat.skipChunk,
      ``Gnosis.Compiler.Machine.Named.Flat.functionCase,
      ``Gnosis.Compiler.Machine.Named.Flat.simulation,
      ``Gnosis.Compiler.Machine.Named.Flat.execution,
      ``Gnosis.Compiler.Machine.Named.Flat.correspondence,
      ``Gnosis.Compiler.Machine.Named.Flat.Corresponds.complete,
      ``Gnosis.Compiler.Machine.Named.Flat.safety,
      ``Gnosis.Compiler.Machine.Named.Flat.checked,
      ``Gnosis.Compiler.Machine.Named.Flat.safeEntry,
      ``Gnosis.Compiler.Machine.IR.validated,
      ``Gnosis.Compiler.Machine.IR.Pattern.Request.literal,
      ``Gnosis.Compiler.Machine.IR.Pattern.argumentsAt,
      ``Gnosis.Compiler.Machine.IR.Pattern.Preserved.trans,
      ``Gnosis.Compiler.Machine.IR.Pattern.Arrives.store,
      ``Gnosis.Compiler.Machine.IR.Pattern.label,
      ``Gnosis.Compiler.Machine.IR.Pattern.Matches.aligned,
      ``Gnosis.Compiler.Machine.IR.Pattern.Matches.possible,
      ``Gnosis.Compiler.Machine.IR.Pattern.covers,
      ``Gnosis.Compiler.Machine.IR.Pattern.Region.Pass.trans,
      ``Gnosis.Compiler.Machine.IR.Pattern.Region.check,
      ``Gnosis.Compiler.Machine.IR.Pattern.Models.putAt,
      ``Gnosis.Compiler.Machine.IR.Pattern.Aligned.storeAt,
      ``Gnosis.Compiler.Machine.IR.Pattern.Models.writeAt,
      ``Gnosis.Compiler.Machine.IR.Pattern.fetch,
      ``Gnosis.Compiler.Machine.IR.Pattern.concrete,
      ``Gnosis.Compiler.Machine.IR.Pattern.inputs,
      ``Gnosis.Compiler.Machine.IR.Pattern.arithmetic,
      ``Gnosis.Compiler.Machine.IR.Pattern.position,
      ``Gnosis.Compiler.Machine.IR.Pattern.initial,
      ``Gnosis.Compiler.Machine.IR.Pattern.bindAfter,
      ``Gnosis.Compiler.Machine.IR.Pattern.slice,
      ``Gnosis.Compiler.Machine.IR.Extends.toBelow,
      ``Gnosis.Compiler.HeapIR.Prefix.tracks,
      ``Gnosis.Compiler.HeapIR.Prefix.resources,
      ``Gnosis.Compiler.HeapIR.Prefix.before,
      ``Gnosis.Compiler.HeapIR.Drives.prefix,
      ``Gnosis.Compiler.HeapIR.Executes.prefixes,
      ``Gnosis.Compiler.Machine.IR.validatedWith,
      ``Gnosis.Compiler.Machine.IR.validityWith,
      ``Gnosis.Compiler.Machine.IR.executeLater,
      ``Gnosis.Compiler.HeapIR.roundTrip,
      ``Gnosis.Compiler.HeapIR.interface,
      ``Gnosis.Compiler.HeapIR.linkage,
      ``Gnosis.Compiler.HeapIR.Drives.follows,
      ``Gnosis.Compiler.HeapIR.Drives.unique,
      ``Gnosis.Compiler.HeapIR.Runs.unique,
      ``Gnosis.Compiler.HeapIR.Executes.stable,
      ``Gnosis.Compiler.HeapIR.Executes.all,
      ``Gnosis.Compiler.HeapIR.play,
      ``Gnosis.Compiler.HeapIR.validate,
      ``Gnosis.Compiler.Machine.IR.IntegerModel.signedValue,
      ``Gnosis.Compiler.Machine.IR.IntegerModel.agreement,
      ``Gnosis.Compiler.Machine.IR.IntegerModel.operation,
      ``Gnosis.Compiler.Machine.IR.IntegerModel.storage,
      ``Gnosis.Compiler.Machine.IR.IntegerModel.word32,
      ``Gnosis.Compiler.Machine.IR.IntegerModel.word64,
      ``Gnosis.Verifier.MemoryWorkflow.Verified.claims,
      ``Gnosis.Verifier.MemoryWorkflow.Verified.inhabited,
      ``Gnosis.Verifier.MemoryWorkflow.Verified.program,
      ``Gnosis.Compiler.Machine.IR.Tracks.step,
      ``Gnosis.Compiler.Machine.IR.scopeAt,
      ``Gnosis.Compiler.Machine.IR.validity,
      ``Gnosis.Compiler.Machine.IR.defined,
      ``Gnosis.Compiler.Machine.IR.confirmed,
      ``Gnosis.Compiler.Machine.IR.read,
      ``Gnosis.Compiler.Machine.IR.registersWrite,
      ``Gnosis.Compiler.Machine.IR.argsRead,
      ``Gnosis.Compiler.Machine.IR.addresses,
      ``Gnosis.Compiler.Machine.IR.localLoad,
      ``Gnosis.Compiler.Machine.IR.addressLabel,
      ``Gnosis.Compiler.Machine.IR.lookupImage,
      ``Gnosis.Compiler.Machine.IR.instruction,
      ``Gnosis.Compiler.Machine.IR.setupImage,
      ``Gnosis.Compiler.Machine.IR.enterImage,
      ``Gnosis.Compiler.Machine.IR.jumpImage,
      ``Gnosis.Compiler.Machine.IR.bodyImage,
      ``Gnosis.Compiler.Machine.IR.startImage,
      ``Gnosis.Compiler.Machine.IR.callable,
      ``Gnosis.Compiler.Machine.IR.callImage,
      ``Gnosis.Compiler.Machine.IR.storeImage,
      ``Gnosis.Compiler.Machine.IR.segmentImage,
      ``Gnosis.Compiler.Machine.IR.related,
      ``Gnosis.Compiler.Machine.IR.execution,
      ``Gnosis.Compiler.Machine.IR.replay,
      ``Gnosis.Compiler.Machine.IR.certified,
      ``Gnosis.Compiler.Machine.IR.checked,
      ``Gnosis.Compiler.Machine.Named.decoded,
      ``Gnosis.Verifier.Stream.ABI.source,
      ``Gnosis.Verifier.Stream.ABI.signatures,
      ``Gnosis.Verifier.Stream.ABI.entryType,
      ``Gnosis.Verifier.Stream.ABI.namesUnique,
      ``Gnosis.Verifier.Stream.ABI.linkage,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.source,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.allowed,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.allocation,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.noWrap,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.keys,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.absent,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.change,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.editValid,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.addValid,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.abstractReplace,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.abstractPush,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.preserve,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.abstractRead,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.stepAgreement,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.agreement,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.initial,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.empty,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.finalState,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.refinement,
      ``Gnosis.Verifier.Stream.WindowAdapter.Attempts.source,
      ``Gnosis.Verifier.Stream.WindowAdapter.Attempts.retry_iff,
      ``Gnosis.Verifier.Stream.WindowAdapter.Attempts.unchanged,
      ``Gnosis.Verifier.Stream.WindowAdapter.Attempts.mismatch,
      ``Gnosis.Verifier.Stream.WindowAdapter.Attempts.erasure,
      ``Gnosis.Verifier.Stream.WindowAdapter.Attempts.refinement,
      ``Gnosis.Verifier.Stream.WindowAdapter.Attempts.expansion,
      ``Gnosis.Verifier.Stream.WindowAdapter.Attempts.insertion,
      ``Gnosis.Verifier.Stream.EntryCase.fileTransfer,
      ``Gnosis.Compiler.Machine.Scalar.compile,
      ``Gnosis.Compiler.Machine.Scalar.selected,
      ``Gnosis.Compiler.Machine.Scalar.Live.add,
      ``Gnosis.Compiler.Machine.Scalar.correspondence,
      ``Gnosis.Compiler.Machine.Scalar.expression,
      ``Gnosis.Compiler.Machine.Scalar.apart,
      ``Gnosis.Compiler.Machine.Scalar.Ready.load,
      ``Gnosis.Compiler.Machine.Scalar.Ready.assign,
      ``Gnosis.Compiler.Machine.Scalar.Ready.extend,
      ``Gnosis.Compiler.Machine.Scalar.Ready.leave,
      ``Gnosis.Compiler.Machine.Scalar.enter,
      ``Gnosis.Compiler.Machine.Scalar.ordered,
      ``Gnosis.Compiler.Machine.Named.lower,
      ``Gnosis.Compiler.Machine.Named.build,
      ``Gnosis.Compiler.Machine.Named.enter,
      ``Gnosis.Compiler.Machine.Named.assign,
      ``Gnosis.Compiler.Machine.Named.extend,
      ``Gnosis.Compiler.Machine.Named.leave,
      ``Gnosis.Compiler.Machine.Named.Selected.eval_eq,
      ``Gnosis.Compiler.Machine.Named.lookup,
      ``Gnosis.Compiler.Machine.Named.simulation,
      ``Gnosis.Compiler.Machine.Named.Image.execution,
      ``Gnosis.Compiler.Machine.Named.rendered,
      ``Gnosis.Compiler.Machine.Named.checked,
      ``Gnosis.Compiler.Machine.Named.ready,
      ``Gnosis.Compiler.Machine.Named.arguments_fit,
      ``Gnosis.Compiler.Machine.Named.sound,
      ``Gnosis.Compiler.Machine.Named.interface,
      ``Gnosis.Compiler.Machine.Named.execution,
      ``Gnosis.Compiler.Machine.Named.text_valid,
      ``Gnosis.Compiler.Machine.Named.safeEntry,
      ``Gnosis.Compiler.Machine.Scalar.Filled.read,
      ``Gnosis.Compiler.Machine.Scalar.Filled.args,
      ``Gnosis.Compiler.Machine.Scalar.instruction,
      ``Gnosis.Compiler.Machine.Scalar.sequence,
      ``Gnosis.Compiler.Machine.Scalar.expressionSafe,
      ``Gnosis.Compiler.Machine.Scalar.Safe.follow,
      ``Gnosis.Compiler.Machine.Scalar.Safe.noFault,
      ``Gnosis.Verifier.Cli.Adapter.startup,
      ``Gnosis.Verifier.Cli.Adapter.selection,
      ``Gnosis.Verifier.Cli.Adapter.byte,
      ``Gnosis.Verifier.Cli.Adapter.selectSL,
      ``Gnosis.Verifier.Cli.Adapter.byteSL,
      ``Gnosis.Verifier.Cli.Adapter.step,
      ``Gnosis.Verifier.Cli.Adapter.trace,
      ``Gnosis.Verifier.Cli.Adapter.source,
      ``Gnosis.Verifier.Cli.Adapter.refinement,
      ``Gnosis.Verifier.Cli.Adapter.probes,
      ``Gnosis.Verifier.Cli.Adapter.handoff,
      ``Gnosis.Verifier.Cli.Adapter.access,
      ``Gnosis.Verifier.Cli.Adapter.named,
      ``Gnosis.Verifier.Cli.Adapter.backed,
      ``Gnosis.Verifier.Stream.Commands.Verified.arguments,
      ``Gnosis.Verifier.Stream.EntryCase.emitted,
      ``Gnosis.Verifier.Stream.EntryCase.flatTransfer,
      ``Gnosis.Verifier.Stream.Executions.Verified.loopBuild,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.projection,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.responds,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.request,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.compareRuns,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.advance,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.reconstruct,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.sameLayout,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.clear,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.inclusion,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.supply,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.supplied,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.determined,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.cancel,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.aligned,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.good,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.resume,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.extendAttempts,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.residual,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.nextRequest,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.fileFits,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.recoverPrefix,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.continuation,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.direct,
      ``Gnosis.Verifier.Stream.Executions.inhabitedRuns,
      ``Gnosis.Verifier.Stream.Executions.Verified.included,
      ``Gnosis.Verifier.Stream.Schedule.close_owns,
      ``Gnosis.Verifier.Stream.Schedule.Legal.resources,
      ``Gnosis.Verifier.Stream.Schedule.Legal.linear,
      ``Gnosis.Verifier.Stream.Exchange.run,
      ``Gnosis.Verifier.Stream.Exchange.reorder_perm,
      ``Gnosis.Verifier.Stream.Exchange.lift,
      ``Gnosis.Verifier.Stream.Exchange.transport,
      ``Gnosis.Verifier.Stream.Symbolic.Block.Valid.exchange,
      ``Gnosis.Verifier.Stream.Symbolic.checkGuard,
      ``Gnosis.Verifier.Stream.Scan.Verified.selection,
      ``Gnosis.Verifier.Stream.Scan.Verified.legal,
      ``Gnosis.Verifier.Stream.Scan.Verified.run,
      ``Gnosis.Verifier.Stream.Schedule.shareStep,
      ``Gnosis.Verifier.Stream.Schedule.sharePath,
      ``Gnosis.Verifier.Stream.Schedule.Legal.shared,
      ``Gnosis.Verifier.Stream.Schedule.agreeByte,
      ``Gnosis.Verifier.Stream.Schedule.observeLoad,
      ``Gnosis.Verifier.Stream.Schedule.borrow,
      ``Gnosis.Verifier.Stream.Schedule.noBorrow,
      ``Gnosis.Verifier.Stream.Schedule.borrowedLoad,
      ``Gnosis.Verifier.Stream.Schedule.frame,
      ``Gnosis.Verifier.Stream.Schedule.framePath,
      ``Gnosis.Verifier.Stream.File.compatibleSelf,
      ``Gnosis.Verifier.Stream.File.determine,
      ``Gnosis.Verifier.Stream.File.transfer,
      ``Gnosis.Verifier.Stream.File.Transfers.realizes,
      ``Gnosis.Verifier.Stream.File.Transfers.family,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.address,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.unique,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.bypass,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.release,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.freed,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.allocate,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.overwrite,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.preserve,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.load,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.placedRun,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.refinement,
      ``Gnosis.Verifier.Stream.Schedule.Legal.physical,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.grants,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.encode_ok,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.splice,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.initialStore,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.free,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.present,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.roundTrip,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.initialModels,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.loadBound,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.storeLoad,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.commit_agrees,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.free,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.Released.noRepeat,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.insert,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.advance,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.execute,
      ``Gnosis.Verifier.Stream.Schedule.checkedRegistry,
      ``Gnosis.Verifier.Stream.Schedule.checkedSize,
      ``Gnosis.Verifier.Stream.Schedule.checkedPlacement,
      ``Gnosis.Verifier.ApiTheory.typed,
      ``Gnosis.Verifier.ApiTheory.frame,
      ``Gnosis.Verifier.ApiTheory.invariant,
      ``Gnosis.Verifier.ApiTheory.follows.trace,
      ``Gnosis.Verifier.ApiTheory.Verified.claims,
      ``Gnosis.Verifier.ApiTheory.Refines.trace,
      ``Gnosis.Verifier.ApiTheory.Refines.initial,
      ``Gnosis.Verifier.ApiTheory.Refines.safe,
      ``Gnosis.Verifier.ApiTheory.Refines.framed,
      ``Gnosis.Verifier.ApiTheory.link,
      ``Gnosis.Verifier.ApiTheory.external,
      ``Gnosis.Verifier.ApiTheory.External.typed,
      ``Gnosis.Verifier.ApiTheory.External.trace,
      ``Gnosis.Verifier.ApiTheory.External.accepts_iff,
      ``Gnosis.Verifier.ApiTheory.ProgramLink.claims,
      ``Gnosis.Verifier.ApiTheory.ProgramLink.usedFamily,
      ``Gnosis.Verifier.ApiTheory.connect,
      ``Gnosis.Verifier.ApiTheory.ProgramLink.invoked,
      ``Gnosis.Verifier.ApiTheory.External.pre_iff,
      ``Gnosis.Verifier.ApiTheory.External.prepend,
      ``Gnosis.Verifier.ApiTheory.Simulation.sound,
      ``Gnosis.Verifier.ApiTheory.loopFile,
      ``Gnosis.Verifier.ApiTheory.certifyLoops,
      ``Gnosis.Verifier.ApiTheory.checkProgramLink,
      ``Gnosis.Verifier.Cli.OptionCode.StopsAt.unique,
      ``Gnosis.Verifier.Cli.OptionCode.Key.unique,
      ``Gnosis.Verifier.Cli.OptionCode.Exit.GuaranteeUsing.total,
      ``Gnosis.Verifier.Release.Driver.paired,
      ``Gnosis.Verifier.Stream.Scan.Driver.select,
      ``Gnosis.Verifier.Stream.Scan.Driver.Selection.matchesEmpty,
      ``Gnosis.Verifier.Stream.Scan.Driver.Selection.reads,
      ``Gnosis.Verifier.Stream.Scan.Driver.attemptedCanonical,
      ``Gnosis.Verifier.Stream.Scan.Driver.Claims.stdin,
      ``Gnosis.Verifier.Stream.Scan.Driver.Claims.operands,
      ``Gnosis.Verifier.Stream.Scan.Driver.Claims.total,
      ``Gnosis.Verifier.Release.Driver.inspect,
      ``Gnosis.Verifier.Release.Driver.check,
      ``Gnosis.Verifier.Release.Driver.Checked.interaction,
      ``Gnosis.Verifier.Release.Driver.guarantee,
      ``Gnosis.Verifier.Release.Driver.sameRow,
      ``Gnosis.Verifier.Release.Driver.Checked.aligned,
      ``Gnosis.Verifier.Release.Driver.replacement,
      ``Gnosis.Verifier.Release.Driver.compare,
      ``Gnosis.Verifier.FileProof.Reader.servicePath,
      ``Gnosis.Verifier.FileProof.Reader.selectedReader,
      ``Gnosis.Verifier.FileProof.Reader.collect,
      ``Gnosis.Verifier.FileProof.Reader.accurateCalls,
      ``Gnosis.Verifier.FileProof.Reader.constantValue,
      ``Gnosis.Verifier.FileProof.Reader.splice,
      ``Gnosis.Verifier.FileProof.Reader.prepare,
      ``Gnosis.Verifier.FileProof.Reader.interaction,
      ``Gnosis.Verifier.FileProof.Reader.selectedOutcome,
      ``Gnosis.Verifier.FileProof.Reader.satisfies,
      ``Gnosis.Verifier.FileProof.Reader.replayAt,
      ``Gnosis.Verifier.FileProof.Reader.resolve,
      ``Gnosis.Verifier.FileProof.Reader.applies_iff,
      ``Gnosis.Verifier.FileProof.Reader.caseCheck,
      ``Gnosis.Verifier.FileProof.Reader.checkExamples,
      ``Gnosis.Verifier.FileProof.Reader.checkCoverage,
      ``Gnosis.Verifier.FileProof.Reader.checkCommands,
      ``Gnosis.Verifier.FileProof.Reader.Commands.guarantee,
      ``Gnosis.Verifier.FileProof.Reader.Commands.paired,
      ``Gnosis.Verifier.FileProof.Reader.supportedOf,
      ``Gnosis.Verifier.FileProof.Reader.Match.same,
      ``Gnosis.Verifier.FileProof.Reader.Match.parsed,
      ``Gnosis.Verifier.FileProof.Reader.together,
      ``Gnosis.Verifier.FileProof.Reader.equivalent,
      ``Gnosis.Verifier.FileProof.Reader.Commands.replacement,
      ``Gnosis.Verifier.FileProof.Reader.checkDispatch,
      ``Gnosis.Verifier.FileProof.Reader.checkState,
      ``Gnosis.Verifier.FileProof.Reader.selectedJob,
      ``Gnosis.Verifier.FileProof.Reader.live,
      ``Gnosis.Verifier.Stream.Statement.IO.Step.keys,
      ``Gnosis.Verifier.Stream.Statement.IO.Step.compatible,
      ``Gnosis.Verifier.Stream.Statement.IO.framePath,
      ``Gnosis.Verifier.Stream.Statement.IO.frameTransfers,
      ``Gnosis.Verifier.Stream.Scan.Reads.stable,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.Accounted.framed,
      ``Gnosis.Verifier.FileProof.Reader.possible,
      ``Gnosis.Verifier.FileProof.Reader.addZero,
      ``Gnosis.Verifier.FileProof.Reader.plus,
      ``Gnosis.Verifier.FileProof.Reader.subOne,
      ``Gnosis.Verifier.FileProof.Reader.checkByte,
      ``Gnosis.Verifier.FileProof.Reader.beginCheck,
      ``Gnosis.Verifier.FileProof.Reader.againCheck,
      ``Gnosis.Verifier.FileProof.Reader.stopCheck,
      ``Gnosis.Verifier.FileProof.Reader.casesFor,
      ``Gnosis.Verifier.FileProof.Reader.checkSteps,
      ``Gnosis.Verifier.FileProof.Reader.Steps.chunkPass,
      ``Gnosis.Verifier.FileProof.Reader.Steps.readPass,
      ``Gnosis.Verifier.FileProof.Reader.Steps.correct,
      ``Gnosis.Verifier.FileProof.Reader.Correct.inhabited,
      ``Gnosis.Verifier.FileProof.Reader.startCheck,
      ``Gnosis.Verifier.FileProof.Reader.restore,
      ``Gnosis.Verifier.FileProof.Reader.Starts.read,
      ``Gnosis.Verifier.FileProof.Reader.Starts.framed,
      ``Gnosis.Verifier.FileProof.Reader.encode,
      ``Gnosis.Verifier.FileProof.Reader.encodeArgs,
      ``Gnosis.Verifier.FileProof.Reader.encodeTrace,
      ``Gnosis.Verifier.FileProof.Reader.checkReturn,
      ``Gnosis.Verifier.FileProof.Reader.checkExit,
      ``Gnosis.Verifier.FileProof.Reader.checkDirect,
      ``Gnosis.Verifier.FileProof.Reader.completed,
      ``Gnosis.Verifier.FileProof.Reader.valid,
      ``Gnosis.Verifier.FileProof.Reader.services,
      ``Gnosis.Verifier.FileProof.Reader.checkJob,
      ``Gnosis.Verifier.FileProof.Reader.fact,
      ``Gnosis.Verifier.FileProof.Reader.checkFact,
      ``Gnosis.Verifier.FileProof.Reader.parse,
      ``Gnosis.Verifier.FileProof.Reader.Checked.guarantee,
      ``Gnosis.Verifier.FileProof.Reader.Checked.paired,
      ``Gnosis.Verifier.FileProof.Reader.Checked.replacement,
      ``Gnosis.Verifier.FileProof.Reader.check,
      ``Gnosis.Verifier.FileProof.Export.scan,
      ``Gnosis.Verifier.FileProof.Loops.Fact.compatible,
      ``Gnosis.Verifier.FileProof.Loops.Fact.recover,
      ``Gnosis.Verifier.FileProof.Loops.Fact.included,
      ``Gnosis.Verifier.FileProof.Loops.Fact.continuable,
      ``Gnosis.Verifier.FileProof.Loops.Fact.inhabited,
      ``Gnosis.Verifier.FileProof.Loops.Fact.services,
      ``Gnosis.Verifier.FileProof.Loops.Checked.services,
      ``Gnosis.Verifier.FileProof.Loops.Fact.transfer,
      ``Gnosis.Verifier.FileProof.Loops.Checked.sameService,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.recorded,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.continueWith,
      ``Gnosis.Verifier.Stream.ProtocolLoop.checkInvariant,
      ``Gnosis.Verifier.FileProof.Loops.meaning,
      ``Gnosis.Verifier.FileProof.Loops.covers,
      ``Gnosis.Verifier.FileProof.Loops.checkVisit,
      ``Gnosis.Verifier.FileProof.Loops.code_eq,
      ``Gnosis.Verifier.FileProof.Loops.startCheck,
      ``Gnosis.Verifier.FileProof.Loops.exitCheck,
      ``Gnosis.Verifier.FileProof.Loops.edgeCheck,
      ``Gnosis.Verifier.FileProof.Loops.iterate,
      ``Gnosis.Verifier.FileProof.Loops.inductionStep,
      ``Gnosis.Verifier.FileProof.Loops.attach,
      ``Gnosis.Verifier.FileProof.Loops.sound,
      ``Gnosis.Verifier.FileProof.Loops.chain,
      ``Gnosis.Verifier.FileProof.Loops.proof,
      ``Gnosis.Verifier.FileProof.Loops.checkFact,
      ``Gnosis.Verifier.FileProof.Loops.Checked.guarantee,
      ``Gnosis.Verifier.FileProof.Loops.check,
      ``Gnosis.Verifier.FileProof.Loops.shared,
      ``Gnosis.Verifier.FileProof.Loops.Checked.paired,
      ``Gnosis.Verifier.FileProof.Loops.Checked.replacement,
      ``Gnosis.Verifier.FileProof.Loops.invoked,
      ``Gnosis.Verifier.FileProof.Loops.Linked.guarantee,
      ``Gnosis.Verifier.FileProof.Loops.link,
      ``Gnosis.Verifier.FileProof.Devices.route,
      ``Gnosis.Verifier.Stream.ProtocolLoop.joinPath,
      ``Gnosis.Verifier.ApiTheory.Product.checkLoop,
      ``Gnosis.Verifier.FileProof.Streams.Checked.paired,
      ``Gnosis.Verifier.FileProof.Heap.Checked.paired,
      ``Gnosis.Verifier.ApiTheory.Product.invocation,
      ``Gnosis.Verifier.ApiTheory.Product.checkPath,
      ``Gnosis.Verifier.FileProof.Devices.Linked.guarantee,
      ``Gnosis.Verifier.FileProof.Devices.check,
      ``Gnosis.Verifier.FileProof.Streams.consume,
      ``Gnosis.Verifier.Stream.File.includedOfReplay,
      ``Gnosis.Verifier.FileProof.Streams.fact,
      ``Gnosis.Verifier.FileProof.Streams.checkRow,
      ``Gnosis.Verifier.FileProof.Streams.Checked.guarantee,
      ``Gnosis.Verifier.FileProof.Streams.check,
      ``Gnosis.Verifier.FileProof.Heap.consume,
      ``Gnosis.Verifier.FileProof.Heap.fact,
      ``Gnosis.Verifier.FileProof.Heap.Checked.guarantee,
      ``Gnosis.Verifier.FileProof.Heap.check,
      ``Gnosis.Verifier.FileProof.Streams.shared,
      ``Gnosis.Verifier.FileProof.Streams.Checked.replacement,
      ``Gnosis.Verifier.FileProof.Heap.sameHeap,
      ``Gnosis.Verifier.FileProof.Heap.shared,
      ``Gnosis.Verifier.FileProof.Heap.Checked.replacement,
      ``Gnosis.Verifier.Release.Evidence.exportExecutions,
      ``Gnosis.Verifier.MemoryWorkflow.Build.Holds.agreement,
      ``Gnosis.Verifier.MemoryWorkflow.Build.checkCase,
      ``Gnosis.Verifier.MemoryWorkflow.Build.Artifact.guarantee,
      ``Gnosis.Verifier.MemoryWorkflow.Build.build,
      ``Gnosis.Verifier.Stream.Schedule.restored,
      ``Gnosis.Verifier.Stream.Schedule.checkRestored,
      ``Gnosis.Verifier.MemoryWorkflow.Mixed.Verified.resources,
      ``Gnosis.Verifier.Stream.File.Transfers.withRegistry,
      ``Gnosis.Verifier.Release.Evidence.lifetime,
      ``Gnosis.Verifier.Release.Receipt.lifetime,
      ``Gnosis.Verifier.Stream.Schedule.checkedLifetime,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.Owned.start,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.Owned.vacant,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.Owned.domain,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.Owned.empty,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.Owned.advance,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.Run.owned,
      ``Gnosis.Verifier.Stream.Decision.reflects,
      ``Gnosis.Verifier.Stream.Decision.forces,
      ``Gnosis.Verifier.MemoryWorkflow.Mixed.joint,
      ``Gnosis.Verifier.MemoryWorkflow.Mixed.sound,
      ``Gnosis.Verifier.MemoryWorkflow.Mixed.Verified.program,
      ``Gnosis.Verifier.MemoryWorkflow.Mixed.verify,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.C.search,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.C.missing,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.C.abort,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.C.release_ok,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.C.free,
      ``Gnosis.Verifier.Stream.Decision.sound,
      ``Gnosis.Verifier.Stream.Decision.before,
      ``Gnosis.Verifier.Stream.Scan.Strategy.dispatch,
      ``Gnosis.Verifier.ApiTheory.Product.interleave,
      ``Gnosis.Verifier.ApiTheory.Product.projectPath,
      ``Gnosis.Verifier.ApiTheory.Product.loop,
      ``Gnosis.Verifier.ApiTheory.Product.Checked.claims,
      ``Gnosis.Verifier.ApiTheory.Product.Checked.invoked,
      ``Gnosis.Verifier.ApiTheory.Product.check,
      ``Gnosis.Verifier.Release.Receipt.artifact,
      ``Gnosis.Verifier.Release.Receipt.transfers,
      ``Gnosis.Verifier.Stream.File.Transfers.both,
      ``Gnosis.Verifier.Stream.Scan.Emitted.filePaths,
      ``Gnosis.Verifier.Stream.Scan.Emitted.fileFold,
      ``Gnosis.Verifier.Stream.Scan.Emitted.fileExits,
      ``Gnosis.Verifier.CliCopy.Emitted.fileExits,
      ``Gnosis.Verifier.Stream.File.strengthen,
      ``Gnosis.Verifier.Stream.File.Transfers.claims,
      ``Gnosis.Verifier.Stream.File.checkedClaims,
      ``Gnosis.Verifier.Stream.Scan.Emitted.executionClaims,
      ``Gnosis.Verifier.CliCopy.Emitted.executionClaims,
      ``Gnosis.Verifier.Stream.Scan.Emitted.transfers,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Holds.conserves,
      ``Gnosis.Verifier.Stream.ProtocolLoop.progressOfRank,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Holds.noInfinite,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Holds.maximal,
      ``Gnosis.Verifier.CliCopy.Emitted.session,
      ``Gnosis.Verifier.CliCopy.Emitted.transfers,
      ``Gnosis.Compiler.Machine.Scalar.rendered,
      ``Gnosis.Compiler.Machine.Blocks.Frames.unpack_bytes,
      ``Gnosis.Compiler.Machine.Blocks.Frames.decode_pack,
      ``Gnosis.Compiler.Machine.Blocks.Frames.view_set,
      ``Gnosis.Compiler.Machine.Blocks.Frames.view_fresh,
      ``Gnosis.Compiler.Machine.Blocks.Frames.room,
      ``Gnosis.Compiler.Machine.Blocks.Frames.run_eq,
      ``Gnosis.Compiler.Machine.Blocks.Frames.execution,
      ``Gnosis.Verifier.Stream.Lowering.blockExecution,
      ``Gnosis.Verifier.Stream.Lowering.preserve,
      ``Gnosis.Verifier.Stream.Lowering.agree_frame,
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
    ``Gnosis.Verifier.Stream.Fragment.transport,
    ``Gnosis.Verifier.Stream.Statement.Derives, ``Gnosis.Verifier.Stream.Statement.Returns,
    ``Gnosis.Verifier.Stream.Statement.bounded]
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
  let stmt <- collect ``Gnosis.Verifier.Stream.Statement.Finishes
  for name in [``Gnosis.Verifier.ApiEmbedding.quoted, ``Gnosis.Libraries.Statements.Completion.entry,
      ``Gnosis.Libraries.Statements.runSlot, ``Gnosis.Libraries.Statements.loopSlot,
      ``Gnosis.Libraries.Lexical.readSlot, ``Gnosis.Libraries.Lexical.writeSlot,
      ``Gnosis.Libraries.Evaluation.evalSlot, ``Gnosis.Libraries.Operators.opSlot,
      ``Gnosis.Libraries.Scalar.signedSlot, ``Gnosis.Libraries.Scalar.unsignedSlot,
      ``Gnosis.Libraries.Word.addSlot] do
    unless stmt.contains name do throwError "statement execution bypasses {name}"
  for name in [``Gnosis.Verifier.Stream.Step, ``Gnosis.Verifier.Flow.Run,
      ``Gnosis.Verifier.Stream.Primitive.Unary, ``Gnosis.Verifier.Stream.Binary,
      ``Gnosis.Verifier.Stream.Embedded.Checked, ``Gnosis.Language.evalStmt, ``Gnosis.Language.evalExpr,
      ``Gnosis.Verifier.Stream.Local.Read, ``Gnosis.Verifier.Stream.Local.Write,
      ``Gnosis.Language.EvalEnv.assign, ``Gnosis.Language.EvalEnv.lookup?] do
    if stmt.contains name then throwError "statement query depends on external steps via {name}"
  logInfo "Checked recursive SL statement, expression, lexical and operator dependencies."
  let buffers <- collect ``Gnosis.Verifier.Stream.Statement.Buffers.Runs
  for name in [``Gnosis.Libraries.Effects.path, ``Gnosis.Libraries.Statements.Completion.entry,
      ``Gnosis.Libraries.Memory.Buffer.stepSlot, ``Gnosis.Libraries.Memory.Allocator.stepSlot] do
    unless buffers.contains name do throwError "buffer execution bypasses {name}"
  for name in [``Gnosis.Language.evalStmt, ``Gnosis.Language.Memory.Transition,
      ``Gnosis.Verifier.Stream.Statement.Buffers.Step, ``Gnosis.Libraries.Api.Path,
      ``Gnosis.Libraries.Memory.Allocator.perform] do
    if buffers.contains name then throwError "buffer query uses external semantics via {name}"
  logInfo "Checked independence of the linked SL buffer lifetime judgment."
  for query in [``Gnosis.Verifier.Stream.Statement.IO.Runs, ``Gnosis.Verifier.Stream.Copy.Buffer.Runs] do
    let transfers <- collect query
    for name in [``Gnosis.Libraries.Effects.path, ``Gnosis.Libraries.Statements.Completion.entry,
        ``Gnosis.Libraries.Memory.Transfers.stepSlot, ``Gnosis.Libraries.Memory.Channel.latestSlot,
        ``Gnosis.Libraries.Memory.Channel.Access.window, ``Gnosis.Libraries.Memory.Channel.chunkSlot,
        ``Gnosis.Libraries.Memory.Allocator.stepSlot] do
      unless transfers.contains name do throwError "{query} bypasses {name}"
    for name in [``Gnosis.Language.evalStmt, ``Gnosis.Libraries.Api.Path, ``Session,
        ``Gnosis.Verifier.Stream.Statement.IO.Step, ``Gnosis.Verifier.Stream.Statement.IO.Owned,
        ``Gnosis.Verifier.Stream.Copy.Buffer.Action, ``Gnosis.Verifier.Stream.Scan.Reads,
        ``Gnosis.Libraries.Memory.Channel.view, ``Gnosis.Libraries.Memory.Channel.Access.Slice,
        ``Gnosis.Libraries.Memory.Allocator.perform] do
      if transfers.contains name then throwError "{query} depends on external semantics via {name}"
  logInfo "Checked independence of both linked SL transfer judgments."
  let argv <- collect ``Gnosis.Verifier.Stream.Statement.Argv.Runs
  for name in [``Gnosis.Libraries.Effects.path, ``Gnosis.Libraries.Statements.Completion.entry,
      ``Gnosis.Libraries.Arguments.lookupSlot, ``Gnosis.Libraries.Arguments.stepSlot,
      ``Gnosis.Libraries.Scalar.signedSlot] do
    unless argv.contains name do throwError "argument execution bypasses {name}"
  for name in [``Gnosis.Language.evalStmt, ``Gnosis.Libraries.Api.Path,
      ``Gnosis.Verifier.Stream.Statement.Argv.Step, ``Gnosis.Verifier.Stream.Statement.Argv.Valid,
      ``Gnosis.Verifier.Stream.Statement.Argv.value, ``Gnosis.Libraries.Arguments.get,
      ``Gnosis.Libraries.Arguments.result, ``Gnosis.Verifier.Cli.invoke] do
    if argv.contains name then throwError "argument execution uses external semantics via {name}"
  let selector <- collect ``Gnosis.Verifier.Cli.Selector.check
  unless selector.contains ``Gnosis.Verifier.Cli.invoke &&
      selector.contains ``Gnosis.Verifier.Stream.Statement.Argv.Runs &&
      selector.contains ``Gnosis.Compiler.Machine.Trace.follow do
    throwError "selector checking bypassed its policy, SL execution or target"
  if selector.contains ``Gnosis.Verifier.Cli.Selector.propose then
    throwError "selector checker trusts its proposed trace"
  let replay <- collect ``Gnosis.Verifier.Stream.Statement.Request.replay_safe
  for name in [``Gnosis.Libraries.Api.Evidence.replay_iff, ``Logic.Reasoning.Higher.Wire.replay_sound,
      ``Gnosis.Verifier.Stream.Statement.Request.contract] do
    unless replay.contains name do throwError "request replay bypasses {name}"
  let full <- collect ``Gnosis.Verifier.Stream.BufferSource.Verified.returns_iff
  for name in [``Gnosis.Verifier.Stream.Statement.Finite.Buffer.covers,
      ``Gnosis.Verifier.Stream.Statement.Finite.Buffer.larger,
      ``Gnosis.Verifier.Stream.Statement.Finite.request_safe,
      ``Gnosis.Verifier.Stream.Statement.Finite.Buffer.exact,
      ``Gnosis.Verifier.Stream.Statement.Finite.Scenario.witness,
      ``Gnosis.Verifier.Stream.Statement.Finite.Outline.supported,
      ``Gnosis.Verifier.Stream.Statement.Finite.stmt_safe,
      ``Gnosis.Verifier.Stream.Statement.Finite.expr_safe,
      ``Gnosis.Verifier.Stream.Statement.Finite.outcomes_iff,
      ``Gnosis.Verifier.Stream.Statement.Control.Plan.entry,
      ``Gnosis.Verifier.Stream.Statement.Buffers.agreement] do
    unless full.contains name do throwError "entry theorem bypasses {name}"
  let sourceProof <- collect ``Gnosis.Verifier.Stream.BufferSource.verify
  for name in [``Gnosis.Prover.Reasoning.solve, ``Gnosis.Prover.Reasoning.Lemma.applyAt,
      ``Logic.Reasoning.Higher.Wire.replay] do
    unless sourceProof.contains name do throwError "control proof bypasses {name}"
  if sourceProof.contains ``Gnosis.Verifier.Stream.Statement.Finite.direct then
    throwError "control proof bypasses submitted lemmas"
  let base <- collect ``Gnosis.Verifier.Stream.Statement.Finite.check
  for name in [``Gnosis.Verifier.Stream.Statement.Safe, ``Gnosis.Verifier.Stream.Statement.EntrySafe,
      ``Gnosis.Verifier.Stream.Statement.Control.Plan.SupportedBy,
      ``Gnosis.Verifier.Stream.Statement.Buffers.Step, ``Logic.Reasoning.Higher.Derives] do
    if base.contains name then throwError "finite checker depends on {name}"
  let whole <- collect ``Gnosis.Verifier.Stream.BufferSource.Verified.target
  for name in [``Gnosis.Verifier.Stream.BufferSource.Verified.returns,
      ``Gnosis.Verifier.Stream.Lowering.supportedWordExecution, ``Gnosis.Compiler.Machine.checked_ok,
      ``Gnosis.Compiler.Machine.Blocks.Frames.execution] do
    unless whole.contains name do throwError "buffer target proof bypasses {name}"
  logInfo "Checked finite service, control and return-set dependencies."
  let joins <- collect ``Gnosis.Verifier.Stream.Statement.Control.Plan.entry
  for name in [``Gnosis.Verifier.Stream.Statement.SafeStmt.seq,
      ``Gnosis.Verifier.Stream.Statement.SafeStmt.branch, ``Gnosis.Verifier.Stream.Statement.SafeStmt.loop,
      ``Gnosis.Verifier.Stream.Statement.Control.transfer, ``Logic.Reasoning.Higher.Wire.replay_iff] do
    unless joins.contains name do throwError "control replay bypasses {name}"
  let req <- collect ``Gnosis.Verifier.Stream.Statement.Request.goal
  for name in [``Gnosis.Libraries.Requests.enabled, ``Gnosis.Verifier.ApiEmbedding.query,
      ``Gnosis.Verifier.Stream.Primitive.request] do
    unless req.contains name do throwError "R request bypasses {name}"
  for name in [``Gnosis.Verifier.Stream.Statement.Safe, ``Gnosis.Verifier.Stream.Statement.Enabled,
      ``Gnosis.Verifier.Stream.Statement.Request.TypedEnabled] do
    if req.contains name then throwError "R request relies on {name}"
  let report <- collect ``Gnosis.Verifier.Stream.Statement.Request.execution
  for name in [``Gnosis.Verifier.Stream.Statement.EntrySafe.inspect,
      ``Gnosis.Verifier.Stream.Scripted.site, ``Gnosis.Verifier.Stream.Statement.Safe.residual,
      ``Gnosis.Verifier.Stream.Statement.Prefix.identify, ``Gnosis.Verifier.Stream.Statement.Request.strongest,
      ``Gnosis.Verifier.Stream.Statement.Prefix.agreement] do
    unless report.contains name do throwError "R execution report bypasses {name}"
  let witness <- collect ``Gnosis.Verifier.Stream.EntryCase.realize
  for name in [``Gnosis.Verifier.Stream.Statement.atFuel, ``Gnosis.Verifier.Stream.Statement.bounded,
      ``Gnosis.Verifier.Stream.Statement.entry_iff, ``Gnosis.Verifier.Stream.Statement.Argv.Checks,
      ``Gnosis.Verifier.Stream.Lowering.supportedWordExecution,
      ``Gnosis.Compiler.Machine.Blocks.Frames.execution] do
    unless witness.contains name do throwError "reviewed execution bypasses {name}"
  for client in [``Gnosis.Verifier.CliCopy.verify, ``Gnosis.Verifier.Stream.Scan.verify] do
    let check <- collect client
    for name in [``Gnosis.Verifier.LinkProof.check, ``Gnosis.Prover.Reasoning.replay,
        ``Gnosis.Verifier.Cli.OptionCode.link, ``Logic.Reasoning.Higher.Wire.replay,
        ``Gnosis.Verifier.Stream.EntryCase.check, ``Gnosis.Verifier.Cli.Grammar.witnesses,
        ``Gnosis.Verifier.Stream.EntryCase.realize] do
      unless check.contains name do throwError "{client} bypasses {name}"
  for root in [``Gnosis.Verifier.Stream.EntryCase.Checked.conclusions,
      ``Gnosis.Verifier.Stream.Executions.Verified.emitted] do
    let facts <- collect root
    for name in [``Gnosis.Prover.Reasoning.Ground.Certified.sound,
        ``Gnosis.Prover.Reasoning.Replayed.sound, ``Logic.Reasoning.Higher.Wire.replay_sound] do
      unless facts.contains name do throwError "execution theorem bypasses {name}"
  for root in [``Gnosis.Verifier.Stream.Executions.verify, ``Gnosis.Verifier.CliCopy.verify,
      ``Gnosis.Verifier.Stream.Scan.verify] do
    let used <- collect root
    for name in [``Gnosis.Prover.Reasoning.Ground.check, ``Gnosis.Verifier.Stream.EntryCase.validate,
        ``Gnosis.Verifier.Stream.EntryCase.Inputs.agree, ``Gnosis.Verifier.Stream.EntryCase.verifyPattern,
        ``Gnosis.Verifier.Stream.EntryCase.realize, ``Logic.Reasoning.Higher.Wire.replay] do
      unless used.contains name do throwError "execution verifier bypasses {name}"
  logInfo "Checked reviewed driver executions in SL and both compiler models."
  for root in [``Gnosis.Verifier.Stream.Scan.Verified.parsing,
      ``Gnosis.Verifier.CliCopy.Checked.successful] do
    let used <- collect root
    for name in [``Gnosis.Prover.Reasoning.Checked.use,
        ``Logic.Reasoning.Higher.Wire.replay_sound, ``Logic.Reasoning.Higher.Derives.soundness,
        ``Gnosis.Verifier.Cli.Grammar.reviewed_iff, ``Gnosis.Verifier.Cli.OptionCode.Linked.parse,
        ``Gnosis.Verifier.Cli.OptionCode.parseLoop, ``Gnosis.Verifier.Cli.OptionCode.iteration,
        ``Gnosis.Verifier.Cli.OptionCode.reactRuns, ``Gnosis.Verifier.Cli.Verified.guarantee,
        ``Gnosis.Verifier.Cli.OptionCode.classified, ``Gnosis.Verifier.Cli.Lookup.codes,
        ``Gnosis.Verifier.Cli.OptionCode.longRuns, ``Gnosis.Verifier.Cli.OptionCode.shortRuns] do
      unless used.contains name do throwError "{root} bypasses {name}"
    for name in [``Gnosis.Verifier.Cli.Selector.propose, ``Gnosis.Verifier.Stream.EntryCase.realize] do
      if used.contains name then throwError "{root} uses concrete execution from {name}"
  let loops <- collect ``Gnosis.Verifier.Stream.ProtocolLoop.certify
  for name in [``Gnosis.Prover.Reasoning.LoopRule.apply,
      ``Gnosis.Prover.Reasoning.LoopRule.check,
      ``Gnosis.Verifier.Stream.ProtocolLoop.iterations,
      ``Gnosis.Verifier.Stream.Symbolic.checkGuard,
      ``Gnosis.Verifier.Stream.Symbolic.Block.Valid.exchange,
      ``Gnosis.Verifier.Stream.Exchange.transport,
      ``Gnosis.Verifier.Stream.ProtocolLoop.lifetime,
      ``Gnosis.Verifier.Stream.ProtocolLoop.poolPath,
      ``Gnosis.Verifier.Stream.Pool.clean,
      ``Gnosis.Verifier.Stream.Pool.Follows.reuse,
      ``Gnosis.Verifier.Stream.Pool.Reply.included,
      ``Gnosis.Verifier.Stream.ProtocolLoop.pathBalance,
      ``Gnosis.Verifier.Stream.ProtocolLoop.checkWord,
      ``Gnosis.Verifier.Stream.ProtocolLoop.clean,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.Safe.accounted,
      ``Gnosis.Verifier.Stream.Symbolic.change, ``Gnosis.Verifier.Stream.Iterates.step,
      ``Gnosis.Verifier.Stream.ProtocolLoop.shift, ``Gnosis.Verifier.Stream.Runs.invoke,
      ``Gnosis.Verifier.Stream.EntryCase.exactScript, ``Gnosis.Prover.Reasoning.Ground.check] do
    unless loops.contains name do throwError "missing general loop proof dependency {name}"
  for name in [``Gnosis.Verifier.Stream.EntryCase.verifyPattern, ``Gnosis.Verifier.Stream.Scan.scan_correct,
      ``Gnosis.Verifier.Stream.Scan.Fold.oracle, ``Gnosis.Verifier.Cli.OptionCode.parseLoop] do
    if loops.contains name then throwError "general loop induction depends on {name}"
  let verifiedLoops <- collect ``Gnosis.Verifier.Stream.Executions.verify
  unless verifiedLoops.contains ``Gnosis.Verifier.Stream.ProtocolLoop.certify do
    throwError "unchecked protocol loops"
  for name in [``Gnosis.Verifier.Stream.Helpers.verify,
      ``Gnosis.Verifier.Stream.Helpers.rules,
      ``Gnosis.Verifier.Stream.Helpers.exported,
      ``Gnosis.Verifier.Stream.Helpers.Linked.frame,
      ``Gnosis.Verifier.Stream.Helpers.checkChain,
      ``Gnosis.Verifier.Stream.Helpers.Frame.append,
      ``Gnosis.Verifier.Stream.Helpers.Frame.extend,
      ``Gnosis.Verifier.Stream.ProtocolLoop.markers_calls,
      ``Gnosis.Verifier.Stream.Helpers.checkEffects,
      ``Gnosis.Verifier.Stream.Helpers.Updates.read,
      ``Gnosis.Verifier.Stream.Helpers.Updates.append,
      ``Gnosis.Verifier.Stream.Helpers.Footprint.extend,
      ``Gnosis.Verifier.Stream.Pool.deliver,
      ``Gnosis.Verifier.Stream.Pool.effect,
      ``Gnosis.Verifier.Stream.Pool.Reply.included,
      ``Gnosis.Verifier.Stream.Helpers.Frame.sequence,
      ``Gnosis.Verifier.Stream.Helpers.projection,
      ``Gnosis.Verifier.Stream.Helpers.events_calls,
      ``Gnosis.Verifier.Stream.Helpers.coverage,
      ``Gnosis.Verifier.Stream.Helpers.output,
      ``Gnosis.Verifier.Stream.Helpers.Frame.drop,
      ``Gnosis.Verifier.Stream.Helpers.releaseEffect,
      ``Gnosis.Verifier.Stream.Symbolic.deriveUsing] do
    unless verifiedLoops.contains name do throwError "helper verification bypasses {name}"
  let reuse <- collect ``Gnosis.Verifier.Stream.Helpers.rules
  let chain <- collect ``Gnosis.Verifier.Stream.Helpers.checkChain
  for name in [``Gnosis.Verifier.Stream.Helpers.verify,
      ``Gnosis.Verifier.Stream.Symbolic.deriveUsing,
      ``Gnosis.Verifier.Stream.Helpers.coverage,
      ``Gnosis.Verifier.Stream.Helpers.checkEffects,
      ``Gnosis.Verifier.Stream.Helpers.checkFrame,
      ``Gnosis.Verifier.Stream.EntryCase.realize] do
    if reuse.contains name || chain.contains name then throwError "helper reuse reruns {name}"
  let paths <- collect ``Gnosis.Verifier.Stream.Scan.verify
  for name in [``Gnosis.Verifier.Stream.Scan.Paths.oracle, ``Gnosis.Verifier.Stream.Scan.Paths.cases_sound,
      ``Gnosis.Verifier.Cli.OptionCode.Paths.inhabit, ``Gnosis.Verifier.Cli.OptionCode.Paths.firstByte,
      ``Gnosis.Verifier.Stream.Symbolic.check, ``Gnosis.Verifier.Stream.Symbolic.derive,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.check, ``Gnosis.Verifier.Stream.Scan.summary_valid,
      ``Gnosis.Verifier.Stream.Scan.scan_correct, ``Gnosis.Verifier.Stream.Scan.Reads.segment,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.Safe.output, ``Gnosis.Verifier.Stream.OutputTrace.Path.exact,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.Safe.routed, ``Gnosis.Verifier.Stream.ServiceTrace.complete,
      ``Gnosis.Verifier.Stream.ServiceTrace.access, ``Gnosis.Verifier.Stream.Statement.Argv.agreement,
      ``Gnosis.Verifier.Stream.ServiceTrace.buffer, ``Gnosis.Verifier.Stream.OutputTrace.decode,
      ``Gnosis.Libraries.Output.strict, ``Gnosis.Libraries.Output.put, ``Gnosis.Libraries.Output.diagnostic,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.Safe.observed, ``Gnosis.Verifier.Stream.Scan.Reads.observed,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.Safe.accounted, ``Gnosis.Verifier.Stream.Statement.IO.clean,
      ``Gnosis.Verifier.Stream.Statement.IO.agreement, ``Gnosis.Verifier.Cli.OptionCode.Paths.resume] do
    unless paths.contains name do throwError "missing path obligation {name}"
  for root in [``Gnosis.Verifier.Stream.Commands.verify, ``Gnosis.Verifier.Stream.Scan.verify,
      ``Gnosis.Verifier.CliCopy.verify] do
    let exits <- collect root
    for name in [``Gnosis.Verifier.Cli.outcomes, ``Gnosis.Verifier.Cli.OptionCode.rejectLoop,
        ``Gnosis.Verifier.Cli.OptionCode.rejectRuns, ``Gnosis.Verifier.Cli.OptionCode.parseLoop,
        ``Gnosis.Verifier.Stream.Quote.valid, ``Gnosis.Verifier.Cli.OptionCode.Exit.Message.services,
        ``Gnosis.Verifier.Cli.OptionCode.Exit.Message.sanitized, ``Gnosis.Verifier.Stream.ServiceTrace.complete,
        ``Gnosis.Verifier.Stream.Symbolic.Charge.test, ``Gnosis.Verifier.Stream.Symbolic.restrict_actual,
        ``Gnosis.Verifier.Stream.EntryCase.realize, ``Gnosis.Prover.Reasoning.Ground.check] do
      unless exits.contains name do throwError "{root} bypasses CLI obligation {name}"
  let nested <- collect ``Gnosis.Verifier.Stream.Exits.direct
  for name in [``Gnosis.Verifier.Cli.OptionCode.Projection.values,
      ``Gnosis.Verifier.Cli.OptionCode.Projection.check, ``Gnosis.Verifier.Cli.OptionCode.Projection.reached,
      ``Gnosis.Verifier.Stream.Symbolic.Silent.Checked.continue, ``Gnosis.Verifier.Stream.Symbolic.Silent.replay,
      ``Gnosis.Verifier.Cli.OptionCode.Tree.total, ``Gnosis.Verifier.Cli.OptionCode.Tree.group,
      ``Gnosis.Verifier.Cli.OptionCode.Tree.Arrived.wrap, ``Gnosis.Verifier.Cli.OptionCode.parseLoop,
      ``Gnosis.Verifier.Stream.Statement.Argv.branch, ``Gnosis.Verifier.Cli.Grammar.reviewed_iff] do
    unless nested.contains name do throwError "missing nested dispatch obligation {name}"
  for name in [``Gnosis.Verifier.Stream.EntryCase.verifyPattern, ``Gnosis.Verifier.Stream.Scan.scan_correct] do
    if nested.contains name then throwError "CLI verification depends on {name}"
  let via <- collect ``Gnosis.Verifier.Stream.Exits.via
  for name in [``Gnosis.Verifier.Cli.Driver.Linked.execution, ``Gnosis.Verifier.Cli.Driver.rejection] do
    unless via.contains name do throwError "exit proof misses {name}"
  let arrival <- collect ``Gnosis.Verifier.Stream.Commands.Verified.arrival
  for name in [``Gnosis.Verifier.Cli.OptionCode.Tree.Early.excludes,
      ``Gnosis.Verifier.Cli.OptionCode.Tree.Located, ``Gnosis.Prover.Reasoning.Ground.Certified.witness] do
    unless arrival.contains name do throwError "admitted command proof misses {name}"
  for root in [``Gnosis.Verifier.Stream.Executions.Verified.loopClaims,
      ``Gnosis.Verifier.Stream.Commands.Verified.emitted, ``Gnosis.Verifier.Stream.Scan.Emitted.exitClaims,
      ``Gnosis.Verifier.CliCopy.Emitted.exitClaims] do
    let proof <- collect root
    for name in [``Gnosis.Prover.Reasoning.Ground.Certified.sound, ``Logic.Reasoning.Higher.Wire.replay_sound,
        ``Gnosis.Compiler.Machine.checked_ok] do
      unless proof.contains name do throwError "{root} bypasses {name}"
  logInfo "Checked CLI exit coverage, nested dispatch, quoted arguments and driver proof dependencies."
  let folds <- collect ``Gnosis.Verifier.Stream.Scan.Fold.oracle
  unless paths.contains ``Gnosis.Verifier.Stream.Scan.Fold.oracle do
    throwError "missing operand induction"
  for name in [``Gnosis.Verifier.Stream.Symbolic.Chain.loop, ``Gnosis.Verifier.Stream.Symbolic.change,
      ``Gnosis.Verifier.Stream.Symbolic.Charge.test, ``Gnosis.Verifier.Stream.Scan.Fold.cover,
      ``Gnosis.Verifier.Stream.Scan.Reads.coverCanonical, ``Gnosis.Verifier.Stream.Scan.Fold.expected_eq,
      ``Gnosis.Verifier.Stream.Scan.Fold.render_eq, ``Gnosis.Verifier.Stream.Symbolic.restrict_actual,
      ``Gnosis.Verifier.Stream.Echo.valid, ``Gnosis.Verifier.Stream.Scan.block_valid,
      ``Gnosis.Verifier.Stream.Scan.Fold.services, ``Gnosis.Verifier.Stream.Scan.Fold.accounting,
      ``Gnosis.Verifier.Stream.Scan.Fold.visitsExist, ``Gnosis.Verifier.Stream.ServiceTrace.compose,
      ``Gnosis.Verifier.Stream.Copy.descriptors_iff, ``Gnosis.Verifier.Stream.Scan.Fold.release,
      ``Gnosis.Verifier.Stream.Scan.Spec.meaning, ``Gnosis.Verifier.Stream.Scan.count_le,
      ``Gnosis.Verifier.Cli.OptionCode.Linked.parse, ``Gnosis.Verifier.LinkProof.Checked.parsingRule] do
    unless folds.contains name do throwError "missing operand obligation {name}"
  let edges <- collect ``Gnosis.Verifier.Stream.Symbolic.change
  for name in [``Gnosis.Verifier.Stream.Scan.scan_correct, ``Gnosis.Verifier.Stream.Echo.valid,
      ``Gnosis.Verifier.Stream.EntryCase.realize, ``Gnosis.Language.executeWithFuel] do
    if edges.contains name then throwError "general loop edge depends on {name}"
  let files <- collect ``Gnosis.Verifier.Stream.Scan.Emitted.foldClaims
  for name in [``Gnosis.Prover.Reasoning.Ground.Certified.sound, ``Logic.Reasoning.Higher.Wire.replay_sound,
      ``Gnosis.Compiler.Machine.checked_ok] do
    unless files.contains name do throwError "fold claims bypass {name}"
  logInfo "Checked loop induction, descriptor replay, output and per-input sums."
  let symbolic <- collect ``Gnosis.Verifier.Stream.Symbolic.check
  for name in [``Gnosis.Verifier.Stream.Scan.scan_correct, ``Gnosis.Verifier.Stream.Scan.reader,
      ``Gnosis.Verifier.Stream.EntryCase.verifyPattern, ``Gnosis.Verifier.Cli.OptionCode.Linked.parse,
      ``Gnosis.Language.executeWithFuel] do
    if symbolic.contains name then throwError "general symbolic execution depends on {name}"
  let pathClaims <- collect ``Gnosis.Verifier.Stream.Scan.Emitted.pathClaims
  for name in [``Gnosis.Prover.Reasoning.Ground.Certified.sound, ``Logic.Reasoning.Higher.Wire.replay_sound,
      ``Gnosis.Compiler.Machine.checked_ok] do
    unless pathClaims.contains name do throwError "entry path claim bypasses {name}"
  logInfo "Checked symbolic execution, parser coverage, resource accounting and R path claims."
  let linked <- collect ``Gnosis.Verifier.CliCopy.Checked.successful
  for name in [``Gnosis.Verifier.LinkProof.Checked.selectionRule, ``Gnosis.Verifier.LinkProof.Checked.runRule,
      ``Gnosis.Verifier.CliCopy.Checked.throughMain, ``Gnosis.Verifier.Cli.Driver.selection,
      ``Gnosis.Verifier.Stream.Copy.Buffer.guarantee, ``Gnosis.Verifier.Stream.Copy.Session.operands] do
    unless linked.contains name do throwError "linked copy guarantee bypasses {name}"
  let checkedCopy <- collect ``Gnosis.Verifier.CliCopy.verify
  unless checkedCopy.contains ``Gnosis.Verifier.Cli.OptionCode.projects do
    throwError "missing selector projection check"
  logInfo "Checked R link proofs, symbolic argument parsing and copy driver dependencies."
  let pairDriver <- collect ``Gnosis.Verifier.Release.Driver.replacement
  for name in [``Gnosis.Verifier.Release.Driver.sameRow, ``Gnosis.Verifier.Release.Driver.Checked.aligned,
      ``Gnosis.Verifier.Cli.OptionCode.StopsAt.unique, ``Gnosis.Verifier.Cli.OptionCode.Exit.GuaranteeUsing.total,
      ``Gnosis.Verifier.Stream.Scan.Driver.Claims.total, ``Gnosis.Verifier.Cli.Grammar.reviewed_iff] do
    unless pairDriver.contains name do throwError "driver comparison skipped {name}"
  let rejected <- collect ``Gnosis.Verifier.Cli.OptionCode.Exit.sound
  for name in [``Gnosis.Verifier.Cli.OptionCode.Key.unique, ``Gnosis.Verifier.Cli.OptionCode.rejectLoop] do
    unless rejected.contains name do throwError "rejected argument lost location or key {name}"
  let driver <- collect ``Gnosis.Verifier.CliCopy.Invocation.allOperands
  for name in [``Gnosis.Verifier.Cli.Grammar.reviewed_iff, ``Gnosis.Verifier.Cli.Grammar.agreement,
      ``Gnosis.Verifier.Cli.Driver.selection, ``Gnosis.Libraries.InputView.exact,
      ``Gnosis.Verifier.CliCopy.Checked.throughMain, ``Gnosis.Verifier.Cli.Driver.Linked.execution,
      ``Gnosis.Verifier.Stream.Copy.Buffer.exact, ``Gnosis.Verifier.Stream.Scripted.replay,
      ``Gnosis.Verifier.Stream.Copy.TargetRun.ofExecution, ``Gnosis.Verifier.Stream.Statement.invokeAt,
      ``Gnosis.Libraries.Statements.invokeOneAt] do
    unless driver.contains name do throwError "input driver bypasses {name}"
  logInfo "Checked independent SL argument access, selector replay and main execution."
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
  for name in [``Gnosis.Verifier.Stream.Scan.Verified.run, ``Gnosis.Verifier.Stream.Exchange.transport,
      ``Gnosis.Verifier.Stream.Scan.Verified.guarantee, ``Gnosis.Verifier.Stream.Scan.reads,
      ``Gnosis.Verifier.Stream.Scan.transition, ``Gnosis.Verifier.Stream.Scan.Action.runs,
      ``Gnosis.Verifier.Stream.Scan.Spec.noOverflow, ``Gnosis.Verifier.Stream.Scan.target,
      ``Gnosis.Verifier.Stream.Lowering.statement, ``Gnosis.Verifier.Stream.Runs.sound] do
    unless scan.contains name do throwError "scan build bypasses {name}"
  for root in [``Gnosis.Verifier.Stream.Scan.Emitted.guarantee,
      ``Gnosis.Verifier.Cli.Verified.emitted, ``Emitted.sourceGuarantee] do
    let deps <- collect root
    unless deps.contains ``Gnosis.Verifier.Stream.Statement.Finishes do
      throwError "{root} omits the SL statement guarantee"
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
  for root in [``Gnosis.Compiler.Machine.Blocks.execute, ``Gnosis.Compiler.Machine.Blocks.Frames.execute] do
    let target <- collect root
    for name in [``Gnosis.Compiler.Machine.run, ``Gnosis.Compiler.Machine.eval,
        ``Gnosis.Compiler.Machine.Blocks.layout, ``Gnosis.Compiler.Machine.Blocks.emit,
        ``Gnosis.Language.evalStmt, ``Gnosis.Language.evalExpr, ``Gnosis.Compiler.compileProgram] do
      if target.contains name then throwError "{root} uses an earlier evaluator or generation via {name}"
  let finite <- collect ``Gnosis.Compiler.Machine.Blocks.Frames.execute
  if finite.contains ``Gnosis.Compiler.Machine.Blocks.run then
    throwError "finite frames delegate execution to the abstract slot machine"
  for name in [``Gnosis.Compiler.Machine.Blocks.Frames.decode, ``Gnosis.Compiler.Machine.Blocks.Frames.pack,
      ``Gnosis.Compiler.Machine.Blocks.Frames.write, ``Gnosis.Compiler.Machine.Blocks.steps] do
    unless finite.contains name do throwError "finite block target bypasses {name}"
  for root in [``Gnosis.Verifier.Stream.Scan.Emitted.guarantee, ``Gnosis.Verifier.Cli.Verified.emitted] do
    let deps <- collect root
    for name in [``Gnosis.Verifier.Stream.Lowering.preserve, ``Gnosis.Compiler.Machine.Blocks.statement,
        ``Gnosis.Compiler.Machine.Blocks.Frames.run_eq, ``Gnosis.Compiler.Machine.Below.plays] do
      unless deps.contains name do throwError "{root} bypasses {name}"
  let machineScalar <- collect ``Gnosis.Compiler.Machine.Scalar.run
  for name in [``Gnosis.Compiler.Machine.Blocks.steps, ``Gnosis.Compiler.Machine.Blocks.Op.step,
      ``Gnosis.Compiler.Machine.eval, ``Gnosis.Compiler.Machine.Scalar.compile,
      ``Gnosis.Language.evalExpr] do
    if machineScalar.contains name then throwError "scalar evaluator delegates to {name}"
  let native <- collect ``Gnosis.Verifier.Cli.Adapter.refinement
  for name in [``Gnosis.Verifier.Cli.Driver.agreement, ``Gnosis.Verifier.Stream.Statement.Argv.agreement,
      ``Gnosis.Runtime.Arguments.Body.run, ``Gnosis.Runtime.Arguments.Body.text,
      ``Gnosis.Verifier.Cli.Adapter.selection, ``Gnosis.Verifier.Cli.Adapter.byte,
      ``Gnosis.Verifier.Cli.Adapter.source, ``Gnosis.Verifier.Cli.Adapter.trace] do
    unless native.contains name do throwError "argument adapter proof bypasses {name}"
  let supplied <- collect ``Gnosis.Verifier.Stream.Commands.Verified.arguments
  for name in [``Gnosis.Verifier.Stream.Commands.Verified.arrival,
      ``Gnosis.Verifier.Cli.Adapter.probes, ``Gnosis.Verifier.Cli.Adapter.byte,
      ``Gnosis.Verifier.Cli.OptionCode.Projection.Slots.read,
      ``Gnosis.Verifier.Cli.OptionCode.Tree.Located.operands] do
    unless supplied.contains name do throwError "parser argument bridge bypasses {name}"
  let implementation <- collect ``Gnosis.Verifier.Cli.Adapter.execute
  for name in [``Gnosis.Verifier.Cli.Driver.advance, ``Gnosis.Libraries.Arguments.get,
      ``Gnosis.Libraries.InputView.select] do
    if implementation.contains name then throwError "argument runtime delegates to {name}"
  let service <- collect ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.Finished
  for name in [``Gnosis.Verifier.Stream.ProtocolLoop.Path, ``Gnosis.Verifier.Stream.ProtocolLoop.Holds,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Conserves, ``Gnosis.Verifier.Stream.EntryCase.Exact,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.Transfer, ``Gnosis.Compiler.Machine.execute] do
    if service.contains name then throwError "modeled execution premise assumes {name}"
  for name in [``Gnosis.Compiler.Machine.IR.run, ``Gnosis.Verifier.Stream.WindowAdapter.Attempts.run] do
    unless service.contains name do throwError "modeled execution premise skips {name}"
  let composed <- collect ``Gnosis.Verifier.Stream.Executions.Verified.loopBuild
  for name in [``Gnosis.Compiler.Machine.Named.Flat.safeEntry,
      ``Gnosis.Compiler.Machine.IR.certified, ``Gnosis.Compiler.Machine.IR.segmentImage,
      ``Gnosis.Compiler.Machine.IR.instruction, ``Gnosis.Compiler.Machine.IR.enterImage,
      ``Gnosis.Compiler.Machine.IR.confirmed, ``Gnosis.Compiler.Machine.IR.replay,
      ``Gnosis.Verifier.Stream.ABI.linkage, ``Gnosis.Verifier.Stream.ABI.source,
      ``Gnosis.Verifier.Stream.ABI.signatures, ``Gnosis.Verifier.Stream.EntryCase.fileTransfer,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.agreement,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.projection,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.responds,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.request,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.compareRuns,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.advance,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.reconstruct,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.sameLayout,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.clear,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.inclusion,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.supply,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.supplied,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.determined,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.cancel,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.aligned,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.good,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.resume,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.extendAttempts,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.residual,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.nextRequest,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.fileFits,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.recoverPrefix,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.continuation,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.direct,
      ``Gnosis.Verifier.Stream.Executions.inhabitedRuns,
      ``Gnosis.Verifier.Stream.WindowAdapter.Attempts.erasure,
      ``Gnosis.Verifier.Stream.WindowAdapter.Attempts.refinement,
      ``Gnosis.Verifier.Stream.WindowAdapter.Attempts.insertion,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.empty,
      ``Gnosis.Verifier.Stream.WindowAdapter.Linked.allocation,
      ``Gnosis.Compiler.Machine.Named.safeImage,
      ``Gnosis.Compiler.Machine.Named.Flat.simulation, ``Gnosis.Compiler.Machine.Named.Flat.invoke,
      ``Gnosis.Compiler.Machine.Named.Flat.enterFrame, ``Gnosis.Compiler.Machine.Named.Flat.safety,
      ``Gnosis.Compiler.Machine.Named.Flat.correspondence,
      ``Gnosis.Verifier.Stream.EntryCase.flatTransfer,
      ``Gnosis.Verifier.Stream.EntryCase.transfer, ``Gnosis.Verifier.Stream.ProtocolLoop.Lifetime,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Holds.framed,
      ``Gnosis.Verifier.Stream.Helpers.Linked.atCalls,
      ``Gnosis.Verifier.Stream.Helpers.Linked.frame,
      ``Gnosis.Verifier.Stream.Helpers.Frame.append,
      ``Gnosis.Verifier.Stream.Helpers.Footprint.meaning,
      ``Gnosis.Verifier.Stream.Helpers.Footprint.append,
      ``Gnosis.Verifier.Stream.Pool.ReadEffects,
      ``Gnosis.Verifier.Stream.Pool.Delivered,
      ``Gnosis.Verifier.Stream.Helpers.Holds.meaning,
      ``Gnosis.Verifier.Stream.Helpers.memory_iff,
      ``Gnosis.Verifier.Stream.Helpers.exported,
      ``Gnosis.Verifier.Stream.ProtocolLoop.PoolSafety.cleanup,
      ``Gnosis.Verifier.Stream.ProtocolLoop.PoolSafety.output,
      ``Gnosis.Verifier.Stream.ProtocolLoop.PoolSafety.replies,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Balanced,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Holds.lifetime, ``Gnosis.Verifier.Stream.ProtocolLoop.Holds.balanced,
      ``Gnosis.Prover.Reasoning.Ground.Certified.witness, ``Gnosis.Prover.Reasoning.Ground.Certified.sound,
      ``Logic.Reasoning.Higher.Wire.replay_sound] do
    unless composed.contains name do throwError "protocol build bypasses {name}"
  let safe <- collect ``Gnosis.Compiler.Machine.Named.safeEntry
  for name in [``Gnosis.Compiler.Machine.Scalar.ordered, ``Gnosis.Compiler.Machine.Scalar.instruction,
      ``Gnosis.Compiler.Machine.Scalar.Ready.load, ``Gnosis.Compiler.Machine.Scalar.Ready.leave,
      ``Gnosis.Compiler.Machine.Scalar.Ready.assign, ``Gnosis.Compiler.Machine.Scalar.Ready.extend,
      ``Gnosis.Compiler.Machine.Named.sound, ``Gnosis.Compiler.Machine.Named.arguments_fit,
      ``Gnosis.Compiler.Machine.Named.text_valid, ``Gnosis.Compiler.Machine.Named.Image.execution] do
    unless safe.contains name do throwError "target safety bypasses {name}"
  for root in [``Gnosis.Verifier.FileProof.Streams.check, ``Gnosis.Verifier.FileProof.Heap.check] do
    let deps <- collect root
    for name in [``Gnosis.Prover.Reasoning.Ground.checkPacket, ``Logic.Reasoning.Higher.Wire.replay,
        ``Gnosis.Compiler.Machine.IR.execute, ``Gnosis.Compiler.Machine.IR.decodeWith,
        ``Gnosis.Verifier.Stream.Schedule.checkRestored] do
      unless deps.contains name do throwError "{root} bypassed {name}"
    for name in [``Gnosis.Verifier.Release.check, ``Gnosis.Verifier.FileProof.Export.executions,
        ``Gnosis.Verifier.FileProof.Export.memory, ``Gnosis.Verifier.MemoryWorkflow.Build.build,
        ``Gnosis.Prover.Reasoning.Ground.check, ``Gnosis.Prover.Reasoning.encode,
        ``Gnosis.Compiler.compileProgram, ``Gnosis.Compiler.HeapIR.compile,
        ``Gnosis.Compiler.HeapIR.play, ``Gnosis.Language.Effects.run,
        ``Gnosis.Language.executeWithFuel, ``Gnosis.Language.ML.parseProgram] do
      if deps.contains name then throwError "{root} depends on {name}"
  let driver <- collect ``Gnosis.Verifier.Release.Driver.inspect
  for name in [``Gnosis.Prover.Reasoning.Ground.Required.holds, ``Gnosis.Prover.Reasoning.Ground.demanded,
      ``Gnosis.Verifier.Stream.Scan.Driver.select, ``Gnosis.Verifier.Stream.Scan.Emitted.filePaths,
      ``Gnosis.Verifier.Stream.Scan.Emitted.fileFold, ``Gnosis.Verifier.Stream.Scan.Emitted.fileExits,
      ``Gnosis.Verifier.Stream.File.transfer] do
    unless driver.contains name do throwError "driver skipped {name}"
  let covered <- collect ``Gnosis.Verifier.Release.Driver.guarantee
  for name in [``Gnosis.Verifier.Stream.Scan.Driver.Claims.total,
      ``Gnosis.Verifier.Stream.Scan.Driver.Claims.operands, ``Gnosis.Verifier.Stream.Scan.Driver.Claims.stdin,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.Accounted.framed,
      ``Gnosis.Verifier.Stream.Statement.IO.framePath] do
    unless covered.contains name do throwError "driver guarantee bypassed {name}"
  for name in [``Gnosis.Verifier.FileProof.Reader.checkCommands, ``Gnosis.Verifier.FileProof.Export.scan,
      ``Gnosis.Verifier.FileProof.Reader.examples, ``Gnosis.Verifier.FileProof.Reader.checkCoverage] do
    if driver.contains name || covered.contains name then throwError "driver coverage depends on {name}"
  let commands <- collect ``Gnosis.Verifier.FileProof.Reader.checkCommands
  for name in [``Gnosis.Verifier.FileProof.Reader.checkCoverage,
      ``Gnosis.Verifier.FileProof.Reader.collect, ``Gnosis.Verifier.FileProof.Reader.interaction,
      ``Gnosis.Verifier.FileProof.Reader.splice, ``Gnosis.Verifier.FileProof.Reader.servicePath,
      ``Gnosis.Prover.Reasoning.Ground.Receipt.extend, ``Logic.Reasoning.Higher.Wire.replay,
      ``Gnosis.Verifier.Cli.Grammar.run, ``Gnosis.Compiler.Machine.IR.Pattern.slice,
      ``Gnosis.Verifier.FileProof.Reader.accurateCalls] do
    unless commands.contains name do throwError "argument replay bypassed {name}"
  for name in [``Gnosis.Verifier.Release.check, ``Gnosis.Verifier.FileProof.Export.scan,
      ``Gnosis.Verifier.Stream.Scan.verify, ``Gnosis.Verifier.Stream.Scan.scan_correct,
      ``Gnosis.Prover.Reasoning.Ground.check, ``Gnosis.Prover.Reasoning.encode,
      ``Gnosis.Compiler.Machine.IR.checked, ``Gnosis.Compiler.compileProgram,
      ``Gnosis.Language.executeWithFuel, ``Gnosis.Language.ML.parseProgram] do
    if commands.contains name then throwError "argument replay depends on {name}"
  let readerReplay <- collect ``Gnosis.Verifier.FileProof.Reader.check
  for name in [``Gnosis.Prover.Reasoning.Ground.checkPacket, ``Logic.Reasoning.Higher.Wire.replay,
      ``Gnosis.Compiler.Machine.IR.Pattern.slice, ``Gnosis.Compiler.Machine.IR.decodeWith,
      ``Gnosis.Compiler.Machine.IR.Pattern.Region.check, ``Gnosis.Verifier.FileProof.Reader.Steps.correct,
      ``Gnosis.Verifier.FileProof.Reader.completed, ``Gnosis.Verifier.Stream.File.includedOfReplay,
      ``Gnosis.Verifier.Stream.Symbolic.Resource.check, ``Gnosis.Verifier.Stream.ServiceTrace.complete,
      ``Gnosis.Verifier.Stream.Statement.IO.framePath, ``Gnosis.Verifier.Stream.Statement.IO.Step.replace] do
    unless readerReplay.contains name do throwError "scan file replay bypassed {name}"
  for name in [``Gnosis.Verifier.Release.check, ``Gnosis.Verifier.FileProof.Export.scan,
      ``Gnosis.Verifier.Stream.Scan.verify, ``Gnosis.Verifier.Stream.Scan.scan_correct,
      ``Gnosis.Prover.Reasoning.Ground.check, ``Gnosis.Prover.Reasoning.encode,
      ``Gnosis.Compiler.Machine.IR.checked, ``Gnosis.Compiler.compileProgram,
      ``Gnosis.Language.executeWithFuel, ``Gnosis.Language.ML.parseProgram] do
    if readerReplay.contains name then throwError "scan file replay depends on {name}"
  let readerFrame <- collect ``Gnosis.Verifier.FileProof.Reader.Starts.framed
  for name in [``Gnosis.Verifier.Stream.Statement.IO.frameTransfers,
      ``Gnosis.Verifier.Stream.Statement.IO.Step.replace, ``Gnosis.Verifier.Stream.Scan.Reads.replay] do
    unless readerFrame.contains name do throwError "scan frame bypassed {name}"
  let loopReplay <- collect ``Gnosis.Verifier.FileProof.Loops.check
  for name in [``Gnosis.Prover.Reasoning.Ground.checkPacket, ``Logic.Reasoning.Higher.Wire.replay,
      ``Gnosis.Compiler.Machine.IR.Pattern.slice, ``Gnosis.Compiler.Machine.IR.executeFrom,
      ``Gnosis.Compiler.Machine.IR.decodeWith, ``Gnosis.Verifier.FileProof.Loops.inductionStep,
      ``Gnosis.Verifier.Stream.ProtocolLoop.live, ``Gnosis.Verifier.Stream.ProtocolLoop.poolSafety,
      ``Gnosis.Verifier.Stream.ProtocolLoop.flow, ``Gnosis.Verifier.Stream.File.includedOfReplay] do
    unless loopReplay.contains name do throwError "loop file replay bypassed {name}"
  let loopDevices <- collect ``Gnosis.Verifier.FileProof.Loops.link
  for name in [``Gnosis.Verifier.ApiTheory.Product.checkLoop, ``Gnosis.Verifier.ApiTheory.Simulation.check,
      ``Gnosis.Verifier.ApiTheory.Product.interleave, ``Gnosis.Verifier.ApiTheory.Product.projectPath] do
    unless loopDevices.contains name do throwError "loop file API checks bypassed {name}"
  for name in [``Gnosis.Verifier.Release.check, ``Gnosis.Verifier.FileProof.Export.loops,
      ``Gnosis.Verifier.Stream.Executions.verify, ``Gnosis.Verifier.Stream.ProtocolLoop.check,
      ``Gnosis.Prover.Reasoning.Ground.check, ``Gnosis.Prover.Reasoning.encode,
      ``Gnosis.Compiler.compileProgram, ``Gnosis.Language.executeWithFuel, ``Gnosis.Language.ML.parseProgram] do
    if loopReplay.contains name || loopDevices.contains name then
      throwError "loop file checks depend on {name}"
  let serviceReplay <- collect ``Gnosis.Verifier.FileProof.Loops.Checked.sameService
  for name in [``Gnosis.Verifier.FileProof.Loops.Fact.transfer,
      ``Gnosis.Verifier.FileProof.Loops.Fact.inhabited,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.recoverPrefix,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.continueWith,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.recorded,
      ``Gnosis.Verifier.Stream.WindowAdapter.Attempts.insertion,
      ``Gnosis.Verifier.Stream.ByteFlow.transfer, ``Gnosis.Prover.Reasoning.Ground.Established.combine] do
    unless serviceReplay.contains name do throwError "standalone service proof bypassed {name}"
  for name in [``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.inclusion,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Inclusion.fileFits,
      ``Gnosis.Verifier.Stream.ProtocolLoop.Holds,
      ``Gnosis.Verifier.Stream.Executions.verify,
      ``Gnosis.Compiler.Machine.IR.checked, ``Gnosis.Compiler.compileProgram,
      ``Gnosis.Language.executeWithFuel] do
    if serviceReplay.contains name then throwError "standalone service proof depends on {name}"
  let deviceReplay <- collect ``Gnosis.Verifier.FileProof.Devices.check
  for name in [``Gnosis.Verifier.ApiTheory.Product.checkPath,
      ``Gnosis.Verifier.ApiTheory.External.accepts_iff,
      ``Gnosis.Verifier.ApiTheory.Product.interleave] do
    unless deviceReplay.contains name do throwError "file API checks bypassed {name}"
  for name in [``Gnosis.Verifier.ApiTheory.Product.check, ``Gnosis.Verifier.Release.check,
      ``Gnosis.Verifier.FileProof.Export.executions, ``Gnosis.Verifier.FileProof.Export.memory,
      ``Gnosis.Compiler.compileProgram, ``Gnosis.Language.executeWithFuel,
      ``Gnosis.Language.ML.parseProgram] do
    if deviceReplay.contains name then throwError "file API checks depend on {name}"
  let heap <- collect ``Gnosis.Compiler.HeapIR.validate
  for name in [``Gnosis.Compiler.Machine.IR.execute, ``Gnosis.Compiler.HeapIR.respond,
      ``Gnosis.Compiler.HeapIR.operation, ``Gnosis.Libraries.Memory.Allocator.perform] do
    unless heap.contains name do throwError "heap execution bypasses {name}"
  for name in [``Gnosis.Compiler.HeapIR.compile, ``Gnosis.Compiler.genStmt,
      ``Gnosis.Compiler.Machine.IR.image, ``Gnosis.Language.Effects.run,
      ``Gnosis.Language.Effects.step, ``Gnosis.Language.evalExpr] do
    if heap.contains name then throwError "heap replay depends on {name}"
  let file <- collect ``Gnosis.Compiler.Machine.IR.run
  for name in [``Gnosis.Compiler.Machine.IR.Reader.lineWith, ``Gnosis.Compiler.Machine.IR.Reader.decl,
      ``Gnosis.Compiler.Machine.IR.scopeWith, ``Gnosis.Compiler.Machine.IR.seek,
      ``Gnosis.Compiler.Machine.IR.enter, ``Gnosis.Compiler.Machine.IR.Op.eval,
      ``Gnosis.Compiler.Machine.IR.segment, ``Gnosis.Compiler.Machine.IR.dispatch] do
    unless file.contains name do throwError "decoded runner bypasses {name}"
  for name in [``Gnosis.Compiler.Machine.Named.Flat.execute, ``Gnosis.Compiler.Machine.IR.image,
      ``Gnosis.Compiler.Machine.Instr.eval, ``Gnosis.Compiler.Machine.Instr.render,
      ``Gnosis.Compiler.Machine.Scalar.RHS.eval, ``Gnosis.Compiler.Machine.Scalar.literal,
      ``Gnosis.Compiler.Machine.Named.Flat.lower, ``Gnosis.Compiler.Machine.Named.execute,
      ``Gnosis.Compiler.Machine.run, ``Gnosis.Compiler.symbol, ``Gnosis.Compiler.llvmType,
      ``Gnosis.Compiler.moduleHeader, ``Gnosis.Compiler.compileProgram] do
    if file.contains name then throwError "decoded runner depends on {name}"
  let chain <- collect ``Gnosis.Verifier.Stream.WindowAdapter.Linked.run
  for name in [``Gnosis.Runtime.Registry.edit, ``Gnosis.Runtime.Registry.lookup,
      ``Gnosis.Runtime.Registry.allocatable, ``Gnosis.Runtime.Window.receive,
      ``Gnosis.Runtime.Window.byte, ``Gnosis.Runtime.Window.send] do
    unless chain.contains name do throwError "linked registry bypasses {name}"
  for name in [``Gnosis.Verifier.Stream.WindowAdapter.execute,
      ``Gnosis.Verifier.Stream.WindowAdapter.Command.run,
      ``Gnosis.Verifier.Stream.Statement.IO.Step] do
    if chain.contains name then throwError "linked registry delegates to {name}"
  let flat <- collect ``Gnosis.Compiler.Machine.Named.Flat.execute
  for name in [``Gnosis.Compiler.Machine.Named.Flat.segment, ``Gnosis.Compiler.Machine.Named.Flat.entry,
      ``Gnosis.Compiler.Machine.Named.Flat.seek, ``Gnosis.Compiler.Machine.Named.Flat.dispatch,
      ``Gnosis.Compiler.Machine.Named.Flat.storing, ``Gnosis.Compiler.Machine.Blocks.Frames.set] do
    unless flat.contains name do throwError "flat evaluator bypasses {name}"
  for name in [``Gnosis.Compiler.Machine.run, ``Gnosis.Compiler.Machine.Named.run,
      ``Gnosis.Compiler.Machine.Scalar.run, ``Gnosis.Compiler.Machine.Scalar.compile,
      ``Gnosis.Compiler.Machine.Blocks.steps, ``Gnosis.Language.evalExpr] do
    if flat.contains name then throwError "flat evaluator delegates to {name}"
  let selected <- collect ``Gnosis.Compiler.Machine.Named.execute
  for name in [``Gnosis.Compiler.Machine.eval, ``Gnosis.Compiler.Machine.run,
      ``Gnosis.Compiler.Machine.Scalar.compile, ``Gnosis.Compiler.Machine.Blocks.steps,
      ``Gnosis.Language.evalExpr, ``Gnosis.Compiler.Machine.Named.build] do
    if selected.contains name then throwError "selected evaluation delegates to {name}"
  let preservation <- collect ``Gnosis.Verifier.Stream.EntryCase.emitted
  for name in [``Gnosis.Compiler.Machine.Named.simulation, ``Gnosis.Compiler.Machine.Named.lookup,
      ``Gnosis.Compiler.Machine.Named.enter, ``Gnosis.Compiler.Machine.Named.assign,
      ``Gnosis.Compiler.Machine.Named.extend, ``Gnosis.Compiler.Machine.Scalar.expression,
      ``Gnosis.Compiler.Machine.Named.printBody, ``Gnosis.Compiler.Machine.checked_ok] do
    unless preservation.contains name do throwError "whole-program preservation bypasses {name}"
  let printer <- collect ``Gnosis.Compiler.Machine.render
  for name in [``Gnosis.Compiler.Machine.Scalar.compile, ``Gnosis.Compiler.Machine.Blocks.emit,
      ``Gnosis.Compiler.Machine.Scalar.Line.text, ``Gnosis.Compiler.Machine.Scalar.distinct] do
    unless printer.contains name do throwError "slot printer bypasses {name}"
  let order <- collect ``Gnosis.Compiler.Machine.Scalar.ordered
  for name in [``Gnosis.Compiler.Machine.Scalar.run, ``Gnosis.Compiler.Machine.Blocks.steps,
      ``Gnosis.Compiler.Machine.eval, ``Gnosis.Compiler.Machine.Scalar.correspondence] do
    if order.contains name then throwError "structural order theorem depends on {name}"
  let emittedScalar <- collect ``Gnosis.Compiler.Machine.Scalar.rendered
  for name in [``Gnosis.Compiler.Machine.Scalar.ordered, ``Gnosis.Compiler.Machine.Scalar.correspondence,
      ``Gnosis.Compiler.Machine.Blocks.expression,
      ``Gnosis.Compiler.Machine.Scalar.run, ``Gnosis.Compiler.Machine.renderTerm] do
    unless emittedScalar.contains name do throwError "printed scalar theorem bypasses {name}"
  for name in [``Gnosis.Compiler.genExpr, ``Gnosis.Compiler.genStmt,
      ``Gnosis.Compiler.genFunction, ``Gnosis.Compiler.compileProgram] do
    if printer.contains name then throwError "slot printer uses source generation via {name}"
  for root in [``Emitted.targetGuarantee, ``Writer.Imported.Emission.targetGuarantee,
      ``Writer.Imported.Units.targetGuarantee, ``Gnosis.Verifier.CliCopy.Checked.guarantee] do
    let proof <- collect root
    for name in [``Gnosis.Verifier.Stream.Lowering.supportedExecution, ``Gnosis.Verifier.Stream.Lowering.supportedStatement,
        ``Gnosis.Verifier.Stream.Lowering.expressions, ``Gnosis.Compiler.Machine.execute_mono,
        ``Gnosis.Compiler.Machine.Trace.next, ``Gnosis.Compiler.Machine.render, ``Copied.target,
        ``TargetRun.ofExecution, ``Gnosis.Compiler.Machine.Blocks.execution,
        ``Gnosis.Compiler.Machine.Blocks.simulation, ``Gnosis.Compiler.Machine.Blocks.expression,
        ``Gnosis.Compiler.Machine.Blocks.execute_mono, ``Gnosis.Compiler.Machine.Blocks.wellFormed,
        ``Gnosis.Compiler.Machine.Blocks.Frames.execution, ``Gnosis.Compiler.Machine.Blocks.Frames.decode_pack,
        ``TargetContract.ofSource, ``Environment.Run.session, ``Gnosis.Language.Linking.resolved] do
      unless proof.contains name do throwError "{root} bypasses {name}"
  logInfo "Checked word execution, block layout, finite frames, slot printer and source proof dependencies."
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
