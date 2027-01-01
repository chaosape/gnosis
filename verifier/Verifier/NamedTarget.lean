import Compiler.IRAgreement
import Compiler.NamedSafety
import Verifier.ExecutionWorkflow
import Verifier.HelperAgreement
import Verifier.FilePrefix
import Verifier.StreamABI

/-! One module per checked build, independent of the script, arguments
and fuel. Each SL execution claim with an exact machine replay transfers
to this same module. Full LLVM and native execution remain outside. -/
namespace Gnosis.Verifier.Stream.EntryCase
open Gnosis.Language Gnosis.Compiler.Machine

def NamedRun (m : Named.Module) (row : EntryCase) (cs : Calls) :=
  exists bound, forall f, bound <= f ->
    (Named.execute m [.w32 row.count.toBitVec] f).follow (events cs) =
      some (.done (Word.encode (.i32 row.status)))

theorem transfer {p : Program} {m : Named.Module}
    (agree : forall args fuel, Named.execute m args fuel = execute (lower p) args fuel)
    (row : EntryCase) (cs : Calls) (exactRun : Exact p row cs) : NamedRun m row cs := by
  let .intro bound enough := exactRun.2
  refine .intro bound ?_
  intro fuel h
  rw [agree]
  exact (enough fuel h).2.1

def FlatRun (m : Named.Module) (row : EntryCase) (cs : Calls) :=
  exists bound, forall f, bound <= f ->
    (Named.Flat.execute m [.w32 row.count.toBitVec] f).follow (events cs) =
      some (.done (Word.encode (.i32 row.status)))

def FileRun (ir entry : String) (row : EntryCase) (cs : Calls) :=
  exists bound, forall f, bound <= f ->
    (IR.run ir entry [.w32 row.count.toBitVec] f).bind (fun t => t.follow (events cs)) =
      some (.done (Word.encode (.i32 row.status)))

theorem flatTransfer {m : Named.Module} {row : EntryCase} {cs : Calls}
    (sim : forall n, Named.Flat.Corresponds m [.w32 n]) (run : NamedRun m row cs) :
    NamedRun m row cs /\ FlatRun m row cs := by
  let .intro bound enough := run
  exact .intro run (.intro (Named.Flat.cost bound) (fun j h =>
    ((sim row.count.toBitVec).forward bound j h).complete (enough bound (Nat.le_refl _))))

theorem fileTransfer {m : Named.Module} {ir entry : String} {row : EntryCase} {cs : Calls}
    (cert : IR.Certified m ir) (name : m.entry = entry)
    (sim : forall n, Named.Flat.Corresponds m [.w32 n]) (run : NamedRun m row cs) :
    NamedRun m row cs /\ FlatRun m row cs /\ FileRun ir entry row cs := by
  let .intro named flat := flatTransfer sim run
  let .intro bound enough := flat
  refine .intro named (.intro flat (.intro bound ?_))
  intro fuel h
  rw [<- name,cert.same]
  exact enough fuel h

theorem emitted {p : Program} {ir : String} (out : checked p = .ok ir) :
    exists m, Named.text m = .ok ir /\ m.entry = p.entry /\
      (forall args fuel, Named.execute m args fuel = execute (lower p) args fuel) /\
      (forall row cs, Exact p row cs -> NamedRun m row cs) := by
  let .intro m (.intro printed (.intro name agree)) := (Named.checked out).2
  exact .intro m (.intro printed (.intro name (.intro agree (transfer agree))))

end Gnosis.Verifier.Stream.EntryCase

namespace Gnosis.Verifier.Stream.Executions
open Gnosis.Language Gnosis.Compiler.Machine Gnosis.Prover.Reasoning
open ProtocolLoop

/-- Use one history for the supplied input, SL transfers, byte
comparison and registry replay. Direct output is interleaved by
Record. Only buffer operations are routed to the registry. -/
def Replayed (limit : Nat) (src : Pool.Supply) (d : Spec) (cs : Calls) :=
  let script := d.before ++ cs ++ d.after
  exists commands registry, exists log : ByteFlow.Log,
    WindowAdapter.execute limit {} commands = some (script.filter Symbolic.Resource.memory,registry) /\
    (forall i, registry.slots i = none) /\
    (exists finalState, WindowAdapter.Linked.run limit {} commands =
        some (script.filter Symbolic.Resource.memory,finalState) /\
      WindowAdapter.Linked.abstractState finalState = registry /\ finalState.nodes = [] /\
      forall delays, WindowAdapter.Attempts.run limit {} none
        (WindowAdapter.Attempts.expand delays 0 commands) =
          some (script.filter Symbolic.Resource.memory,finalState)) /\
    registry.history = log.device.history /\
    Gnosis.Libraries.Api.Path (Pool.Delivered src limit) {}
      (script.filter Symbolic.Resource.memory) log.device /\
    Gnosis.Libraries.Api.Path (ByteFlow.Record limit) {} script log /\
    forall link, d.link = some link ->
      script.all link.allows /\
      ((d.status.code cs = 0 /\ Statement.IO.received registry.history = log.sent) \/
       (d.status.code cs = 1 /\ List.IsPrefix log.sent (Statement.IO.received registry.history)))

theorem replayed {limit : Nat} {d : Spec} {src : Pool.Supply} {cs : Calls}
    (path : Path d d.start cs d.stop) (flow : Conserves d)
    (ok : Supplied limit src (d.before ++ cs ++ d.after)) :
    Replayed limit src d cs := by
  let .intro t (.intro transfer delivered) := ok.1
  let .intro cmds (.intro u (.intro run (.intro hist rep))) := WindowAdapter.replay _ _ _ transfer
  let .intro log (.intro record eq) := (ByteFlow.transfer ..).mp transfer
  subst t
  have clear : forall i, u.slots i = none := by
    intro i
    cases h : u.slots i with
    | none => rfl
    | some b =>
      let .intro _ (.intro live _) := (rep.get h).live
      rw [ok.2.1 _ transfer i] at live
      contradiction
  let .intro finalState (.intro exec eqState) := WindowAdapter.Linked.finalState run
  have noNodes := WindowAdapter.Linked.empty (s := finalState) (by rw [eqState]; exact clear)
  have retries := fun delay =>
    (WindowAdapter.Attempts.insertion delay 0 cmds).trans exec
  refine .intro cmds (.intro u (.intro log (.intro run (.intro clear
    (.intro (.intro finalState (.intro exec (.intro eqState (.intro noNodes retries))))
      (.intro hist (.intro delivered (.intro record ?_))))))))
  . intro link declared
    have f := flow link declared _ path
    rw [hist]
    exact .intro f.1 (f.2 limit log record)

/-- This guarantee cannot be satisfied by an empty set of interactions.
For every in-range input and sufficient capacity at least one modeled
execution finishes, even with any finite pattern of interruptions.
This is an existence result. An adversarial device can still block. -/
def InhabitedRuns (p : Program) (d : Spec) (ir : String) :=
  exists cap, d.windows = some cap /\ forall limit, cap <= limit ->
    forall argv : Gnosis.Libraries.Arguments.View, argv.words.length + 1 < 2^31 ->
      exists calls w commands state, forall delays,
        Inclusion.Finished ir p.entry argv limit calls w
          (WindowAdapter.Attempts.expand delays 0 commands) state

theorem inhabitedRuns {p : Program} {d : Spec} {ir : String}
    (ok : Holds p d) (eligible : Inclusion.eligible d)
    (transfer : forall row cs, EntryCase.Exact p row cs -> EntryCase.FileRun ir p.entry row cs) :
    InhabitedRuns p d ir := by
  simp only [Inclusion.eligible,Inclusion.closed,Bool.and_eq_true,Option.isSome_iff_exists] at eligible
  let .intro link present := eligible.2
  let .intro cap windows := eligible.1.1.2
  refine .intro cap (.intro windows ?_)
  intro limit room argv fits
  let .intro schedule path := ok.live.1
  let .intro actual (.intro _ (.intro walk response)) :=
    ok.poolSafety.supplied cap windows schedule path limit room .zeros
  let .intro commands (.intro _ (.intro _ (.intro _ (.intro _
    (.intro (.intro state (.intro _ (.intro _ (.intro _ delays)))) _))))) :=
    replayed walk ok.conserves response
  let .intro bound run := transfer _ _ (ok.run argv _ fits walk)
  exact .intro _ (.intro _ (.intro commands (.intro state (fun delay =>
    .intro (.intro bound (run bound (Nat.le_refl _)))
      (.intro (Inclusion.direct (ok.conserves link present _ walk).1 response.2.2.2.2.1)
        (delays delay))))))

/-- A single printed target for all protocol paths. The client has
at least one established protocol with a complete path. The theorem
retains every R conclusion, including any stronger combinations. -/
structure LoopBuild (p : Program) (plan : ProtocolLoop.Contract) (ir : String)
    (bindings : List Binding) (helpers : List Helpers.Contract) : Prop where
  exports : Symbolic.Every helpers (Helpers.Meaning p bindings)
  calls : forall d, Holds p d -> FramedCalls d /\ ServiceCoverage d /\ Conserves d
  compiled : Gnosis.Compiler.compileProgram p = .ok ir
  claims : Ground.Supported (plan.meaning (Holds p)) plan.claims
  realized : exists e, List.Mem e plan.atoms /\ Holds p e.2
  traces : forall d, Holds p d -> Inclusion.eligible d ->
    Inclusion.Included p d ir /\ Inclusion.Continuable p d ir /\ InhabitedRuns p d ir
  module : exists m, Named.text m = .ok ir /\ m.entry = p.entry /\
    (ir = Gnosis.Compiler.moduleHeader ++ Named.Flat.definitions m.table /\
      forall f, List.Mem f m.table -> Named.Flat.Safe (Named.Flat.plan f)) /\
    (forall n f, Scalar.Safe .i32 (Named.execute m [.w32 n] f)) /\
    (forall n, Named.Flat.Corresponds m [.w32 n]) /\
    (forall n f, Scalar.Safe .i32 (Named.Flat.execute m [.w32 n] f)) /\
    IR.Certified m ir /\
    (ABI.header = Gnosis.Runtime.StreamABI.source /\ ABI.Calls (IR.image m)) /\
    forall d, Holds p d -> forall (argv : Gnosis.Libraries.Arguments.View) cs,
      argv.words.length + 1 < 2^31 -> Path d d.start cs d.stop ->
      let script := d.before ++ cs ++ d.after
      let row := EntryCase.mk argv script (d.status.code cs)
      Symbolic.Every d.balances (fun b => b.diff (d.counts cs) = b.gap) /\
      (forall cap, d.capacity = some cap -> forall limit, cap <= limit ->
        Symbolic.Resource.Accounted limit script []) /\
      (forall cap, d.pool = some cap -> forall limit, cap <= limit ->
        Pool.Accounted limit script /\ OutputTrace.Guarantee script) /\
      (forall cap, d.windows = some cap -> forall limit, cap <= limit -> forall src,
        exists actual, SameSchedule cs actual /\ Path d d.start actual d.stop /\
          let selected := d.before ++ actual ++ d.after
          let witness := EntryCase.mk argv selected (d.status.code actual)
          Supplied limit src selected /\ Replayed limit src d actual /\ EntryCase.Exact p witness selected /\
            EntryCase.NamedRun m witness selected /\ EntryCase.FlatRun m witness selected /\
            EntryCase.FileRun ir p.entry witness selected) /\
      EntryCase.Exact p row script /\ EntryCase.NamedRun m row script /\ EntryCase.FlatRun m row script /\
        EntryCase.FileRun ir p.entry row script

theorem Verified.loopBuild {impl spec mapping proof ir : String}
    (v : Verified impl spec mapping proof) (out : v.emit = .ok ir)
    {plan : ProtocolLoop.Contract} (declared : v.contract.loops = some plan) :
    LoopBuild v.source plan ir v.bindings v.contract.helpers := by
  have ready := v.loops
  rw [declared] at ready
  generalize v.inductionProof = o at ready
  cases ready with
  | proved pos entry _ cert =>
    let .intro x (.intro s lookup) := entry
    let .intro m (.intro printed (.intro name (.intro agree (.intro safe (.intro sim (.intro flatSafe validEntry)))))) :=
      Named.Flat.safeEntry out lookup
    have certified := IR.certified printed flatSafe validEntry
    refine .mk (fun d m => (v.helperContracts d m).meaning)
      (fun _ h => .intro h.framed (.intro h.poolSafety.replies h.conserves)) (checked_ok out).1 cert.sound (cert.witness pos)
      (fun _ ok eligible => .intro (Inclusion.inclusion out lookup ok (Bool.and_eq_true_iff.mp eligible).1)
        (.intro (Inclusion.continuation certified name agree sim ok eligible)
          (inhabitedRuns ok eligible (fun row cs exactRun =>
            (EntryCase.fileTransfer certified name sim (EntryCase.transfer agree row cs exactRun)).2.2))))
      (.intro m (.intro printed (.intro name (.intro (Named.Flat.printed printed) (.intro safe (.intro sim (.intro flatSafe (.intro certified
        (.intro (ABI.linkage certified.decoded) ?_)))))))))
    intro d h argv cs size path
    have exactRun := h.run argv cs size path
    refine .intro (fun b mem => h.balanced b mem cs path) (.intro ?_ ?_)
    . exact fun cap declared => h.lifetime cap declared cs path
    . exact .intro (fun cap declared limit room =>
        .intro (h.poolSafety.cleanup cap declared cs path limit room)
          (h.poolSafety.output cap declared cs path))
        (.intro (by
          intro cap declared limit room src
          let .intro actual (.intro same (.intro walk ok)) :=
            h.poolSafety.supplied cap declared cs path limit room src
          have run := h.run argv actual size walk
          exact .intro actual (.intro same (.intro walk
            (.intro ok (.intro (replayed walk h.conserves ok)
              (.intro run (EntryCase.fileTransfer certified name sim (EntryCase.transfer agree _ _ run))))))))
          (.intro exactRun (EntryCase.fileTransfer certified name sim (EntryCase.transfer agree _ _ exactRun))))

/-- The extra message from the build command requires eligibility of
all atoms. Even a disjunction therefore establishes at least one
inhabited contract with the converse execution guarantee. -/
theorem Verified.included {impl spec mapping proof ir : String}
    (v : Verified impl spec mapping proof) (out : v.emit = .ok ir)
    {plan : ProtocolLoop.Contract} (declared : v.contract.loops = some plan)
    (eligible : plan.atoms.all (fun e => Inclusion.eligible e.2)) :
    exists e, List.Mem e plan.atoms /\ Holds v.source e.2 /\
      Inclusion.Included v.source e.2 ir /\ Inclusion.Continuable v.source e.2 ir /\
      InhabitedRuns v.source e.2 ir := by
  have build := v.loopBuild out declared
  let .intro e (.intro hit ok) := build.realized
  exact .intro e (.intro hit (.intro ok (build.traces _ ok (List.all_eq_true.mp eligible _ hit))))

end Gnosis.Verifier.Stream.Executions
