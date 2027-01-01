import Compiler.Render
import Compiler.Fuel
import Verifier.MachineAgreement
import Verifier.WriterWorkflow

/-! Connect the checked source proof to structured and block targets. The LLVM
printer is checked for text agreement only. Neither native refinement
nor conformance of foreign services follows from these statements. -/
namespace Gnosis.Verifier.Stream.Copy
open Gnosis.Language Gnosis.Compiler.Machine Lowering

variable {p : Program} {cap n : Nat} {cs : Calls} {io : Result}

/-- All word requests, including their order, the result, and safety
at smaller budgets. The stream model supplies the data behind the counts. -/
structure TargetRun (p : Program) (n : Nat) (cs : Calls) (io : Result) : Prop where
  exactTrace : exists bound, forall fuel, bound <= fuel ->
    (start p n fuel).follow (events cs) = some (.done (Word.encode (.i32 (status io.failed))))
  safe : forall fuel, Fits (start p n fuel) (events cs) (Word.encode (.i32 (status io.failed)))
  blockTrace : exists bound, forall fuel, bound <= fuel ->
    (blockStart p n fuel).follow (events cs) = some (.done (Word.encode (.i32 (status io.failed))))
  blockSafe : forall fuel, Fits (blockStart p n fuel) (events cs) (Word.encode (.i32 (status io.failed)))

theorem TargetRun.ofExecution (typed : checkProgram p = .ok ())
    {arg : String} {body : Stmt}
    (entry : lookupFunction p p.entry = some (.mk p.entry [(arg, .i32)] .i32 body))
    (scope : Statement.Supported body)
    (h : Executes p n cs (status io.failed)) : TargetRun p n cs io := by
  let .intro bound enough := h
  have agree := fun f big => Lowering.supportedExecution typed entry scope (enough f big)
  have blocks (g : Nat) (large : Blocks.cost bound <= g) :
      (blockStart p n g).follow (events cs) = some (.done (Word.encode (.i32 (status io.failed)))) := by
    rw [blockStart, Blocks.Frames.execution]
    exact (Blocks.execution _ _ large).complete (agree bound (Nat.le_refl _))
  refine .mk (.intro bound agree) ?_ (.intro (Blocks.cost bound) blocks) ?_
  . intro f
    exact (execute_mono _ _ (Nat.le_max_left f bound)).fits (agree _ (Nat.le_max_right ..))
  . intro f
    have full := blocks _ (Nat.le_max_right f (Blocks.cost bound))
    rw [blockStart, Blocks.Frames.execution] at full
    rw [blockStart, Blocks.Frames.execution]
    exact (Blocks.execute_mono _ _ (Nat.le_max_left f (Blocks.cost bound))).fits full

theorem Copied.target (h : Copied p cap n cs io) (typed : checkProgram p = .ok ())
    (supported : SupportedEntry p) : TargetRun p n cs io := by
  let .intro _ (.intro entry scope) := supported
  exact TargetRun.ofExecution typed entry scope.supported h.execution

/-- All admitted prefixes predict the symbol and argument words before
a response is supplied. This statement is shared by both evaluators. -/
def Requests (beginRun : Nat -> Nat -> Trace Word) (s : Specification) :=
  forall n es t, n < s.limit -> Environment.Run s.capacity (.start n) es t ->
    forall e z, Environment.Step s.capacity t e z ->
      exists bound, forall fuel, bound <= fuel ->
        exists k, (beginRun n fuel).follow (events (Environment.calls es)) =
          some (.ask (event e.call).symbol (event e.call).args k)

private theorem predictRequests {s : Specification} (beginRun : Nat -> Nat -> Trace Word)
    (all : forall n cs io, n < s.limit -> Protocol.Admitted s.capacity n cs io ->
      exists bound, forall fuel, bound <= fuel ->
        (beginRun n fuel).follow (events cs) = some (.done (Word.encode (.i32 (status io.failed))))) :
    Requests beginRun s := by
  intro n es t small path e z step
  let .intro rest (.intro finish _) := Environment.extend s.capacity z
  have complete := (path.append (.cons step finish)).session.proves
  let .intro bound enough := all n _ _ small complete
  refine .intro bound ?_
  intro fuel big
  have full := enough fuel big
  simp only [events, Environment.calls, List.map_append, List.map_cons] at full
  exact Trace.next full

structure TargetContract (p : Program) (s : Specification) : Prop where
  session : forall n cs io, n < s.limit -> Protocol.Admitted s.capacity n cs io ->
    Copied p s.capacity n cs io /\ TargetRun p n cs io
  request : Requests (start p) s
  blockRequest : Requests (blockStart p) s
  layout : Blocks.WellFormed (Blocks.lower (lower p))

theorem TargetContract.ofSource {s : Specification} (typed : checkProgram p = .ok ())
    (supported : SupportedEntry p)
    (all : forall n cs io, n < s.limit -> Protocol.Admitted s.capacity n cs io ->
      Copied p s.capacity n cs io) : TargetContract p s := by
  have both := fun n cs io small h => (all n cs io small h).target typed supported
  exact .mk (fun n cs io small h => .intro (all n cs io small h) (both n cs io small h))
    (predictRequests _ (fun n cs io small h => (both n cs io small h).exactTrace))
    (predictRequests _ (fun n cs io small h => (both n cs io small h).blockTrace))
    (Blocks.wellFormed _)

variable {impl spec mapping proof : String} {deps : List String}

/-- Ordinary checked build, with no separate writer. -/
theorem Emitted.targetGuarantee {v : Verified impl spec mapping proof deps}
    (a : Emitted v Compiler.Machine.checked) :
    Source.parseProgram impl = .ok v.source /\ Compiler.compileProgram v.source = .ok a.ir /\
    render (lower v.source) = .ok a.ir /\
    exists s, List.Mem s v.contracts /\ s.holds v.source /\ Witnesses v.source s /\
      TargetContract v.source s := by
  let .intro b (.intro hit eq) := List.mem_map.mp a.bound
  let .intro _ _ _ _ _ _ _ ok := v.checked b hit
  have same : b.target v.source = v.source := by simp [Binding.target, eq]
  rw [same] at ok
  let .intro parsed (.intro _ (.intro s (.intro mem (.intro holds (.intro wit all))))) :=
    a.sourceGuaranteeR
  have gen := checked_ok a.compiled
  exact .intro parsed (.intro gen.1 (.intro gen.2 (.intro s (.intro mem (.intro holds
    (.intro wit (.ofSource v.typed ok.supported all)))))))

namespace Writer.Imported
variable {ws wm wi wp : String} {w : Signature ws wm} {i : Interface spec mapping deps}
  {c : Caller i w impl proof} {v : Provider w wi wp}

theorem Linked.supported (_ : Linked c v) : SupportedEntry (program c v) := by
  let .intro b (.intro hit eq) := List.mem_map.mp c.bound
  let .intro s (.intro mem _) := i.covers b hit
  have entry := ((c.entries b s mem).entry.link v.checked.stmt).supported v.service
  have same : b.target (program c v) = program c v := by
    simp [Binding.target, program, Linking.link, eq]
  rw [<- same]
  exact entry

theorem Emission.target {build} (a : Emission c v build) :
    exists s, List.Mem s i.contracts /\ s.holds (program c v) /\ Witnesses (program c v) s /\
      TargetContract (program c v) s := by
  let .intro s (.intro mem (.intro holds (.intro wit (.intro all _)))) :=
    a.sourceGuarantee.2.2.2.2.2
  exact .intro s (.intro mem (.intro holds (.intro wit
    (.ofSource a.linked.typed a.linked.supported all))))

theorem Emission.targetGuarantee (a : Emission c v Compiler.Machine.checked) :
    Compiler.compileProgram (program c v) = .ok a.ir /\ render (lower (program c v)) = .ok a.ir /\
    exists s, List.Mem s i.contracts /\ s.holds (program c v) /\ Witnesses (program c v) s /\
      TargetContract (program c v) s :=
  let gen := checked_ok a.compiled
  .intro gen.1 (.intro gen.2 a.target)

end Writer.Imported
end Gnosis.Verifier.Stream.Copy
