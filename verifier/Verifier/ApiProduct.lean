import Verifier.DevicePath
import Verifier.ApiLoop

/-! Combine independent devices with source execution and loop proofs. -/
namespace Gnosis.Verifier.ApiTheory.Product
open Gnosis.Language (StreamCall)
open Gnosis.Verifier.Stream
open Gnosis.Prover.Reasoning

variable {ds : List Device} {d : Device} {cs : Calls}

def project (d : Device) (plan : ProtocolLoop.Spec) : ProtocolLoop.Spec :=
  {plan with
    before := plan.before.filter (owns d)
    edges := plan.edges.map fun e => {e with calls := e.calls.filter (owns d)}
    after := plan.after.filter (owns d)}

theorem projectPath {plan : ProtocolLoop.Spec} {a b : String}
    (path : ProtocolLoop.Path plan a cs b) :
    ProtocolLoop.Path (project d plan) a (cs.filter (owns d)) b := by
  induction path with
  | done => exact .done
  | @more x y z calls tail step _ ih =>
    rw [List.filter_append]
    exact .more (List.mem_map.mpr (.intro (.mk x calls y) (.intro step rfl))) ih

def covers (ds : List Device) (plan : ProtocolLoop.Spec) :=
  plan.before.all (routed ds) && plan.after.all (routed ds) &&
    plan.edges.all (fun e => e.calls.all (routed ds))

def Loops (ds : List Device) (plan : ProtocolLoop.Spec) :=
  forall cs, ProtocolLoop.Path plan plan.start cs plan.stop ->
    Together ds (plan.before ++ cs ++ plan.after)

theorem loop {plan : ProtocolLoop.Spec} (ok : covers ds plan = true)
    (localPaths : Symbolic.Every ds (fun d => Simulation.AllowsLoop d.link (project d plan))) :
    Loops ds plan := by
  intro calls path
  let .intro pre edges := Bool.and_eq_true_iff.mp ok
  let .intro first last := Bool.and_eq_true_iff.mp pre
  apply interleave
  . have all : calls.all (routed ds) = true := by
      generalize plan.start = x at path
      generalize plan.stop = y at path
      induction path with
      | done => rfl
      | @more a b z script tail edge _ ih =>
        rw [List.all_append]
        exact Bool.and_eq_true_iff.mpr (.intro (List.all_eq_true.mp edges (.mk a script b) edge) ih)
    simp [List.all_append, first, last, all]
  . intro d mem
    unfold Allows
    rw [List.filter_append,List.filter_append]
    exact localPaths d mem _ (projectPath path)

def checkLoop (ds : List Device) (plan : ProtocolLoop.Spec) : Except String (PLift (Loops ds plan)) := do
  if routes : covers ds plan then
    let .up paths <- Symbolic.checkAll
      (q := fun d => Simulation.AllowsLoop d.link (project d plan))
      (fun d => (Simulation.check d.link (project d plan)).mapError
        (fun msg => s!"{d.checked.contract.ns}: {msg}")) ds
    return .up (loop routes paths)
  throw "each call on every loop edge and both boundaries must belong to exactly one API"

def Entry (ds : List Device) (p : Language.Program) (ir : String) (f : EntryCase.Family) :=
  f.Holds p /\ File.Execution p ir f /\ Together ds f.calls

def Cycle (ds : List Device) (p : Language.Program) (ir : String) (plan : ProtocolLoop.Spec) :=
  ProtocolLoop.Holds p plan /\ LoopExecution p ir plan /\ Loops ds plan

def AllCycles (ds : List Device) (p : Language.Program) (ir : String) (plan : Option ProtocolLoop.Contract) :=
  forall t, plan = some t ->
    Ground.Supported (t.meaning (Cycle ds p ir)) t.claims /\
    exists e, List.Mem e t.atoms /\ Cycle ds p ir e.2

def cycles {p : Language.Program} {ir : String}
    (ds : List Device) (transfer : File.Transfers p ir) :
    {plan : Option ProtocolLoop.Contract} -> {o : Option ProtocolLoop.Outline} ->
    ProtocolLoop.Certified p plan o -> Except String (PLift (AllCycles ds p ir plan))
  | _, _, .empty => .ok (.up (fun _ h => nomatch h))
  | some t, some o, .proved pos _ _ cert => do
    let .up extended <- extendFacts (P := ProtocolLoop.Holds p)
      (Q := fun d => LoopExecution p ir d /\ Loops ds d)
      t (fun d h => do
        let .up accepts <- checkLoop ds d
        return .up (.intro (loopFile transfer h) accepts)) cert.ctx cert.known
    return .up (by
      intro t' same
      cases same
      let derivation : Ground.Certified t (Cycle ds p ir) o.proof :=
        .mk cert.lib cert.ctx extended cert.proofs
      exact .intro derivation.sound (derivation.witness pos))

variable {impl spec mapping proof ir : String}
    {v : Executions.Verified impl spec mapping proof}

structure Checked (v : Executions.Verified impl spec mapping proof)
    (ds : List Device) (ir : String) : Prop where
  emitted : v.emit = .ok ir
  distinct : (ds.flatMap fun d => d.link.table.map Prod.snd).Nodup
  multiple : 2 <= ds.length
  premises : Ground.Supported (v.contract.theory.meaning (Entry ds v.source ir)) v.evidence.ctx
  active : ds.all (fun d => v.evidence.ctx.any (uses v.contract.theory EntryCase.Family.calls d)) = true
  loops : AllCycles ds v.source ir v.contract.loops

theorem Checked.claims (ok : Checked v ds ir) :
    Ground.Supported (v.contract.theory.meaning (Entry ds v.source ir))
      v.contract.theory.claims := by
  let proof : Ground.Certified v.contract.theory (Entry ds v.source ir) v.outline :=
    .mk v.evidence.lib v.evidence.ctx ok.premises v.evidence.proofs
  exact proof.sound

theorem Checked.invoked (ok : Checked v ds ir) (mem : List.Mem d ds) :
    exists e, List.Mem e v.contract.theory.atoms /\ Entry ds v.source ir e.2 /\
      exists c, List.Mem c e.2.calls /\ owns d c = true := by
  exact invocation ok.premises ok.active mem

def check (v : Executions.Verified impl spec mapping proof) (ds : List Device)
    (ir : String) (out : v.emit = .ok ir) : Except String (PLift (Checked v ds ir)) := do
  if several : 2 <= ds.length then
    if !decide (ds.map fun d => d.checked.contract.ns).Nodup then throw "duplicate API namespace"
    if unique : (ds.flatMap fun d => d.link.table.map Prod.snd).Nodup then
      have transfer : File.Transfers v.source ir := by
        let .intro _ (.intro _ entry) := v.entry
        exact File.transfer out entry
      let .up more <- extendFacts (P := EntryCase.Family.Holds v.source)
        (Q := fun f => File.Execution v.source ir f /\ Together ds f.calls)
        v.contract.theory (fun f h => do
          let .up paths <- checkPath ds f.calls
          return .up (.intro (transfer.family h) paths)) v.evidence.ctx v.evidence.known
      if active : ds.all fun d => v.evidence.ctx.any (uses v.contract.theory EntryCase.Family.calls d) then
        let .up loops <- cycles ds transfer v.loops
        return .up (.mk out unique several more active loops)
      throw "each device needs an established execution that uses it"
    throw "overlapping API operation bindings"
  throw "expected at least two device bindings"

end Gnosis.Verifier.ApiTheory.Product
