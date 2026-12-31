import Verifier.StreamCoverage
import Verifier.StreamWindow
import Verifier.UniformCopy
import Verifier.BufferedEntry

/-! One source-level guarantee over the same program, calls and bytes.
The byte contents come from the environmental session. The interpreter
sees the arguments and reply counts, and the memory theory sees the data. -/
namespace Gnosis.Verifier.Stream.Copy

open Gnosis.Language
open Gnosis.Language.ProgramMachine.Linear (collect)
open Logic.Reasoning.Adequacy.Quantified.Sequents (holds derives_iff)

/-- Require the closed operation itself, in addition to both linear
context judgments. This prevents a frame from supplying the action. -/
def Authorized : Check := fun g h a =>
  holds .free .empty [] a /\
  (Sequent.mk .before (.tensor .action (.pack .before))).holds g h a /\
  (Sequent.mk .after (.tensor .action (.pack .after))).holds g h a

theorem authorize : Lifts Authorized := by
  intro g h a act
  refine .intro ((derives_iff ..).mpr act) (.intro ?_ ?_)
  . apply (Sequent.holds_iff ..).mpr
    exact .tensorR (Gamma := []) act (collect g)
  . apply (Sequent.holds_iff ..).mpr
    exact .tensorR (Gamma := []) act (collect h)

/-- Observations of one finite execution. Output means acceptance by
the modeled interface. No claim here concerns eventual delivery. -/
structure Copied (p : Program) (cap n : Nat) (calls : Calls) (io : Result) : Prop where
  uniform : UniformCopy.Checked Authorized p cap n calls io (Joint.expected p n calls io)
  joint : Joint.Combined Authorized p cap n calls io (Joint.expected p n calls io)
  protocol : Protocol.Admitted cap n calls io
  control : EntryPath p n calls (status io.failed)
  statement : Statement.Returns p [.i32 (Int32.ofNat n)] calls (.i32 (status io.failed)) []
  execution : Executes p n calls (status io.failed)
  allReturns : forall fuel v t,
    executeWithFuel p [.i32 (Int32.ofNat n)] {} fuel calls = (.returned v,t) ->
      v = .i32 (status io.failed) /\ t = {}
  descriptors : Descriptors calls
  windows : forall before after, calls = before ++ after -> Safe cap .empty before
  memory : MemorySteps cap calls io.received io.accepted Authorized
  balance : io.accepted ++ io.pending = io.received
  drained : io.stopped = false -> io.pending = []
  failedOnStop : io.stopped = true -> io.failed = true
  success : io.failed = false -> io.accepted = io.received

private def accounting (r : Result) : Prop :=
  r.accepted ++ r.pending = r.received /\
  (r.stopped = false -> r.pending = []) /\
  (r.stopped = true -> r.failed = true)

private theorem balanceInvariant : Closed accounting where
  empty := by simp [accounting]
  blocked := by intro bs; simp [accounting]
  emit := by
    intro r bytes h
    exact .intro (by simp [Result.push, h.1]) h.2
  fault := by
    intro r h
    exact .intro h.1 (.intro h.2.1 (fun _ => rfl))
  join := by
    intro a b left right running
    have prior := left.1
    rw [left.2.1 running, List.append_nil] at prior
    refine .intro ?_ (.intro right.2.1 ?_)
    . simp [Result.thenDo, Result.push, prior, right.1]
    . intro stopped
      simp [Result.thenDo, Result.push, right.2.2 stopped]

private theorem accountOf {io} (ok : accounting io) : Joint.Accounted io := by
  refine .mk ok.1 ok.2.1 ok.2.2 ?_
  intro success
  have running : io.stopped = false := by
    cases h : io.stopped with
    | false => rfl
    | true => rw [ok.2.2 h] at success; contradiction
  simpa only [ok.2.1 running, List.append_nil] using ok.1

theorem Protocol.Admitted.accounted {cap n cs io} (h : Protocol.Admitted cap n cs io) :
    Joint.Accounted io := accountOf (h.closed balanceInvariant)

theorem Joint.Checked.combine {p : Program} {cap n cs io call} (h : Joint.Checked p cap n cs io call)
    (size : cap < 2^63) : Joint.Combined Authorized p cap n cs io call := by
  have protocol := h.project.1
  have run := ResourcePlan.travelFromSession authorize size protocol
  let .intro safe mem := Resource.travel_iff.mp run
  exact Joint.combined_iff.mpr (.intro h (.intro safe (.intro mem protocol.accounted)))

theorem Copied.ofUniform {p : Program} {cap n cs io} (supported : SupportedEntry p)
    (uniform : UniformCopy.Checked Authorized p cap n cs io (Joint.expected p n cs io)) :
    Copied p cap n cs io := by
  have joint := UniformCopy.combined_iff.mp uniform
  let .intro entry (.intro safe (.intro mem ok)) := Joint.combined_iff.mp joint
  let .intro admission (.intro _ (.intro path desc)) := entry.project
  have windows (before after : Calls) (split : cs = before ++ after) : Safe cap .empty before := by
    subst cs
    exact Safe.prefix _ safe
  have execution := path.sound
  exact .mk uniform joint admission path ((supported.returns ..).mpr execution)
    execution (entry.allReturns supported) desc windows mem
    ok.balance ok.drained ok.failedOnStop ok.success

/-- Discharging the generated obligations suffices without matching
the reference implementation. This interface takes checked Lean
evidence. The external file checker has a smaller proof vocabulary. -/
theorem conditions.combine {p : Program} {body : Stmt} {cap limit I}
    (entry : lookupFunction p p.entry = some (.mk p.entry [("count", .i32)] .i32 body))
    (scope : Fragment true body)
    (proof : conditions p body (requests cap limit) I) {n cs io}
    (bound : n < limit) (protocol : Protocol.Admitted cap n cs io)
    (resources : Resource.Travel cap Authorized (.live .empty cs [] [] []) (.done io.received io.accepted))
    (desc : Descriptors cs) (ok : Joint.Accounted io) :
    Copied p cap n cs io := by
  have path := proof.path entry (n := n) (cs := cs) (code := status io.failed)
    (.intro bound (.intro io (.intro protocol rfl)))
  exact Copied.ofUniform (.intro body (.intro entry scope)) (UniformCopy.introduce protocol path
    desc resources ok)

theorem conditions.copy {p : Program} {body : Stmt} {cap limit I}
    (entry : lookupFunction p p.entry = some (.mk p.entry [("count", .i32)] .i32 body))
    (scope : Fragment true body) (size : cap < 2^63)
    (proof : conditions p body (requests cap limit) I) {n cs io}
    (bound : n < limit) (protocol : Protocol.Admitted cap n cs io) :
    Copied p cap n cs io :=
  proof.combine entry scope bound protocol (ResourcePlan.travelFromSession authorize size protocol)
    protocol.descriptors protocol.accounted

theorem conditions.copy_iff {p : Program} {body : Stmt} {cap limit : Nat}
    (entry : lookupFunction p p.entry = some (.mk p.entry [("count", .i32)] .i32 body))
    (scope : Fragment true body) (size : cap < 2^63) :
    (exists I, conditions p body (requests cap limit) I) <->
      forall n cs io, n < limit -> Protocol.Admitted cap n cs io -> Copied p cap n cs io := by
  constructor
  . intro h n cs io small session
    let .intro _ checked := h
    exact conditions.copy entry scope size checked small session
  . intro h
    apply (conditions.exact _ entry scope).mpr
    intro n cs code ok
    let .intro small (.intro io (.intro protocol eq)) := ok
    subst code
    exact (h n cs io small protocol).execution

theorem annotated.copy_iff {p : Program} {body : Stmt} {cap limit : Nat}
    (entry : lookupFunction p p.entry = some (.mk p.entry [("count", .i32)] .i32 body))
    (scope : Fragment true body) (size : cap < 2^63) :
    (exists t : Flow.Obligations.Table Annotation, annotated id t p body (requests cap limit)) <->
      forall n cs io, n < limit -> Protocol.Admitted cap n cs io -> Copied p cap n cs io :=
  conditions.finite.trans (conditions.copy_iff entry scope size)

theorem VerifiedContract.copyFromProof {p : Program} {s : Specification} (v : VerifiedContract p s)
    {n cs io} (bound : n < s.limit) (protocol : Protocol.Admitted s.capacity n cs io) :
    Copied p s.capacity n cs io := by
  have small := Nat.lt_of_lt_of_le bound v.safeSizes.2.2.2
  cases v.control with
  | @buffered d body peel ok scope entry same =>
    have checked : annotated (Guards.decode p d.watch) (Guards.table (script body)) p body
        (requests s.capacity s.limit) := by
      apply Guards.certify
      intro count calls code request
      let .intro limit (.intro r (.intro session eq)) := request
      subst code
      exact (SessionEntry.buffered ok same authorize balanceInvariant v.safeSizes.2.1
        (Nat.lt_of_lt_of_le limit v.safeSizes.2.2.2) session).1
    let .intro resources (.intro descriptors account) :=
      (SessionEntry.buffered ok same authorize balanceInvariant v.safeSizes.2.1 small protocol).2
    exact checked.2.combine entry (Peeling.supported ((fragmentWith _ scope).transport same))
      bound protocol resources descriptors (accountOf account)

/-- At the contract's capacity and count bound, the joint R statement
accepts precisely the admitted sessions and the exact entry request. -/
theorem VerifiedContract.joint_iff {p : Program} {s : Specification} (v : VerifiedContract p s)
    {n cs io call} (bound : n < s.limit) :
    Joint.Combined Authorized p s.capacity n cs io call <->
      Protocol.Admitted s.capacity n cs io /\ Joint.expected p n cs io = call := by
  constructor
  . intro h
    exact .intro h.entry.project.1 h.entry.project.2.1
  . intro h
    rw [<- h.2]
    exact (v.copyFromProof bound h.1).joint

theorem VerifiedContract.uniform_iff {p : Program} {s : Specification} (v : VerifiedContract p s)
    {n cs io call} (bound : n < s.limit) :
    UniformCopy.Checked Authorized p s.capacity n cs io call <->
      Protocol.Admitted s.capacity n cs io /\ Joint.expected p n cs io = call :=
  UniformCopy.combined_iff.trans (v.joint_iff bound)

/-- Explicit witnesses for the same contract as the universal result.
These schedules establish nonvacuity, not coverage of the operating system. -/
structure Witnesses (p : Program) (s : Specification) : Prop where
  stdin : forall bytes, exists cs, Copied p s.capacity 0 cs (copied bytes)
  files : forall paths : List Data, 0 < paths.length -> paths.length < s.limit ->
    exists cs, Copied p s.capacity paths.length cs (copied paths.flatten)
  noMemory : forall n, n < s.limit ->
    Copied p s.capacity n [allocate s.capacity (-1), report 0] {failed := true}
  refusal : forall before pending : Data, 0 < pending.length -> pending.length <= s.capacity ->
    forall reply : Int64, reply <= 0 -> exists xs,
      Copied p s.capacity 0 (allocate s.capacity 1 :: (xs ++ refused s.capacity pending reply))
        (interrupted before pending)

theorem Witnesses.ofCopy {p : Program} {s : Specification} (cap : 0 < s.capacity) (limit : 0 < s.limit)
    (copy : forall {n cs io}, n < s.limit -> Protocol.Admitted s.capacity n cs io ->
      Copied p s.capacity n cs io) :
    Witnesses p s where
  stdin bytes := by
    let .intro cs h := Protocol.stdin cap bytes
    exact .intro cs (copy limit h)
  files paths nonempty bound := by
    let .intro cs h := Protocol.files cap paths nonempty
    exact .intro cs (copy bound h)
  noMemory n bound := copy bound
    ((Protocol.Next.noMemory s.capacity n).proves (Protocol.Base.done 0 []).proves)
  refusal before pending nonempty fits reply bad := by
    let .intro xs h := Protocol.refusal before pending nonempty fits reply bad
    exact .intro xs (copy limit h)

theorem VerifiedContract.witnesses {p : Program} {s : Specification} (v : VerifiedContract p s) :
    Witnesses p s :=
  Witnesses.ofCopy v.safeSizes.1 v.safeSizes.2.2.1 v.copyFromProof

theorem VerifiedContract.copy {p : Program} {s : Specification} (v : VerifiedContract p s)
    {n cs io} (bound : n < s.limit) (path : Session s.capacity n cs io) :
    Copied p s.capacity n cs io :=
  v.copyFromProof bound path.proves

/-- Start with a checked submission and choose any audited contract.
The target comes from the binding. The same target satisfies every
client claim and the source copy guarantee over all admitted sessions. -/
theorem Verified.copy {impl spec mapping proof : String} {dependencies : List String}
    (v : Verified impl spec mapping proof dependencies)
    (s : Specification) (member : List.Mem s v.contracts) :
    exists b, List.Mem b v.bindings /\ b.contract = s.name /\ s.holds (b.target v.source) /\
      forall n calls io, n < s.limit -> Session s.capacity n calls io ->
        Copied (b.target v.source) s.capacity n calls io := by
  let .intro b (.intro hit (.intro name ok)) := v.everyContract s member
  exact .intro b (.intro hit (.intro name (.intro ok.correct (fun _ _ _ => ok.copy))))

variable {impl spec mapping proof : String} {deps : List String}

/-- A Linux build identifies an actual bound entry and passes that very
program to the supplied compiler. No semantic property of LLVM is assumed. -/
structure Emitted (v : Verified impl spec mapping proof deps)
    (lower : Program -> Except String String) where
  ir : String
  entry : v.source.entry = "gnosis_main"
  bound : List.Mem v.source.entry (v.bindings.map Binding.entry)
  compiled : lower v.source = .ok ir

def Verified.emit (v : Verified impl spec mapping proof deps)
    (lower : Program -> Except String String) : Except String (Emitted v lower) := do
  if entry : v.source.entry = "gnosis_main" then
    if bound : (v.bindings.map Binding.entry).contains v.source.entry then
      match compiled : lower v.source with
      | .ok ir => return .mk ir entry (List.contains_iff_mem.mp bound) compiled
      | .error msg => throw msg
    else throw "missing binding for Linux entry"
  else throw "Linux build requires gnosis_main"

/-- For the actual bound source entry, the quoted path judgment agrees
with the interpreter on every supplied call list, including lists outside
the contract. This gives no protocol or memory guarantees for those lists. -/
theorem Emitted.entryAgreement {v : Verified impl spec mapping proof deps} {lower}
    (a : Emitted v lower) (count : Nat) (cs : Calls) (code : Int32) :
    EntryPath v.source count cs code <-> Executes v.source count cs code := by
  let .intro b (.intro hit eq) := List.mem_map.mp a.bound
  let .intro _ _ _ _ _ _ _ ok := v.checked b hit
  have same : b.target v.source = v.source := by simp [Binding.target, eq]
  rw [same] at ok
  exact ok.supported.exact count cs code

/-- The selected source entry also has a single recursive SL query.
No protocol assumption is needed for this equivalence. -/
theorem Emitted.statementAgreement {v : Verified impl spec mapping proof deps} {lower}
    (a : Emitted v lower) (count : Nat) (cs : Calls) (code : Int32) :
    EntryPath v.source count cs code <->
      Statement.Returns v.source [.i32 (Int32.ofNat count)] cs (.i32 code) [] := by
  let .intro b (.intro hit eq) := List.mem_map.mp a.bound
  let .intro _ _ _ _ _ _ _ ok := v.checked b hit
  have same : b.target v.source = v.source := by simp [Binding.target, eq]
  rw [same] at ok
  exact (a.entryAgreement count cs code).trans (ok.supported.returns ..).symm

/-- Even outside the chosen contract bounds, the joint statement has
an exact interpretation for the actual emitted source entry. -/
theorem Emitted.jointAgreement {v : Verified impl spec mapping proof deps} {lower}
    (a : Emitted v lower) (cap n : Nat) (cs : Calls) (io : Result) (call : Joint.Request) :
    Joint.Checked v.source cap n cs io call <->
      Session cap n cs io /\ Joint.expected v.source n cs io = call /\
        Executes v.source n cs (status io.failed) := by
  let .intro b (.intro hit eq) := List.mem_map.mp a.bound
  let .intro _ _ _ _ _ _ _ ok := v.checked b hit
  have same : b.target v.source = v.source := by simp [Binding.target, eq]
  rw [same] at ok
  exact Joint.interpreter_iff ok.supported

/-- Exact comparison for the joint R goal at every representable capacity.
It does not require the schedule to be known in advance or the count
to fall below the chosen contract limit. -/
theorem Emitted.combinedAgreement {v : Verified impl spec mapping proof deps} {lower}
    (a : Emitted v lower) {cap : Nat} (size : cap < 2^63) (n : Nat) (cs : Calls)
    (io : Result) (call : Joint.Request) :
    Joint.Combined Authorized v.source cap n cs io call <->
      Session cap n cs io /\ Joint.expected v.source n cs io = call /\
        Executes v.source n cs (status io.failed) := by
  rw [<- a.jointAgreement cap n cs io call]
  exact .intro Joint.Combined.entry (fun h => h.combine size)

theorem Emitted.uniformAgreement {v : Verified impl spec mapping proof deps} {lower}
    (a : Emitted v lower) {cap : Nat} (size : cap < 2^63) (n : Nat) (cs : Calls)
    (io : Result) (call : Joint.Request) :
    UniformCopy.Checked Authorized v.source cap n cs io call <->
      Session cap n cs io /\ Joint.expected v.source n cs io = call /\
        Executes v.source n cs (status io.failed) :=
  UniformCopy.combined_iff.trans (a.combinedAgreement size n cs io call)

/-- The source guarantee for every supported R proof of a session.
Each instance carries both equivalent joint R proofs. Universal quantification
over submissions and the interpreter comparison remain in Lean. -/
theorem Emitted.sourceGuaranteeR {v : Verified impl spec mapping proof deps} {lower}
    (a : Emitted v lower) :
    Source.parseProgram impl = .ok v.source /\ lower v.source = .ok a.ir /\
    exists s, List.Mem s v.contracts /\ s.holds v.source /\ Witnesses v.source s /\
      forall n cs io, n < s.limit -> Protocol.Admitted s.capacity n cs io ->
        Copied v.source s.capacity n cs io := by
  let .intro b (.intro hit eq) := List.mem_map.mp a.bound
  let .intro s _ member _ _ _ _ ok := v.checked b hit
  have same : b.target v.source = v.source := by simp [Binding.target, eq]
  rw [same] at ok
  exact .intro v.parsedSource (.intro a.compiled
    (.intro s (.intro member (.intro ok.correct (.intro ok.witnesses
      (fun _ _ _ => ok.copyFromProof))))))

/-- The observable source guarantee of a successful build. The compiler
equation identifies its input and output, without claiming refinement. -/
theorem Emitted.sourceGuarantee {v : Verified impl spec mapping proof deps} {lower}
    (a : Emitted v lower) :
    Source.parseProgram impl = .ok v.source /\ lower v.source = .ok a.ir /\
    exists s, List.Mem s v.contracts /\ s.holds v.source /\
      forall n cs io, n < s.limit -> Session s.capacity n cs io ->
        Copied v.source s.capacity n cs io := by
  let .intro src (.intro ir (.intro s (.intro member (.intro holds (.intro _ all))))) :=
    a.sourceGuaranteeR
  exact .intro src (.intro ir (.intro s (.intro member (.intro holds
    (fun n cs io bound path => all n cs io bound path.proves)))))

end Gnosis.Verifier.Stream.Copy
