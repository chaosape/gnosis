import Verifier.StreamCoverage
import Verifier.StreamWindow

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

private theorem authorize : Lifts Authorized := by
  intro g h a act
  refine .intro ((derives_iff ..).mpr act) (.intro ?_ ?_)
  . apply (Sequent.holds_iff ..).mpr
    exact .tensorR (Gamma := []) act (collect g)
  . apply (Sequent.holds_iff ..).mpr
    exact .tensorR (Gamma := []) act (collect h)

/-- Observations of one finite execution. Output means acceptance by
the modeled interface. No claim here concerns eventual delivery. -/
structure Copied (p : Program) (cap n : Nat) (calls : Calls) (io : Result) : Prop where
  protocol : Protocol.Admitted cap n calls io
  control : EntryPath p n calls (status io.failed)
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

private theorem invariant : Closed accounting where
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

theorem VerifiedContract.copyFromProof {p : Program} {s : Specification} (v : VerifiedContract p s)
    {n cs io} (bound : n < s.limit) (protocol : Protocol.Admitted s.capacity n cs io) :
    Copied p s.capacity n cs io := by
  have ok : accounting io := protocol.closed invariant
  have control := v.execution _ _ _ (Nat.lt_of_lt_of_le bound v.safeSizes.2.2.2) protocol
  have windows (before after : Calls) (split : cs = before ++ after) : Safe s.capacity .empty before := by
    subst cs
    exact Safe.prefix _ protocol.safe
  refine .mk protocol control control.sound (control.allReturns v.supported) protocol.descriptors windows
    (protocol.memory authorize v.safeSizes.2.1)
    ok.1 ok.2.1 ok.2.2 ?_
  intro success
  have running : io.stopped = false := by
    cases h : io.stopped with
    | false => rfl
    | true => rw [ok.2.2 h] at success; contradiction
  simpa only [ok.2.1 running, List.append_nil] using ok.1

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

theorem VerifiedContract.witnesses {p : Program} {s : Specification} (v : VerifiedContract p s) :
    Witnesses p s where
  stdin bytes := by
    let .intro cs h := Protocol.stdin v.safeSizes.1 bytes
    exact .intro cs (v.copyFromProof v.safeSizes.2.2.1 h)
  files paths nonempty bound := by
    let .intro cs h := Protocol.files v.safeSizes.1 paths nonempty
    exact .intro cs (v.copyFromProof bound h)
  noMemory n bound := v.copyFromProof bound
    ((Protocol.Next.noMemory s.capacity n).proves (Protocol.Base.done 0 []).proves)
  refusal before pending nonempty fits reply bad := by
    let .intro xs h := Protocol.refusal before pending nonempty fits reply bad
    exact .intro xs (v.copyFromProof v.safeSizes.2.2.1 h)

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

/-- The source guarantee for every supported R proof of a session.
Only the session judgment and its induction are internal to higher-order R.
Lean composes the guarantee with control, memory and descriptor proofs. -/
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
