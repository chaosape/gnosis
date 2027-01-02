import Verifier.FilePacket
import Compiler.HeapSafety
import Verifier.Effects

/-! The checker consumes an untrusted tape one call at a time. No
interpreter of source programs and no generator of tapes is needed. -/
namespace Gnosis.Verifier.FileProof.Heap
open Gnosis.Language Gnosis.Compiler Gnosis.Compiler.Machine Gnosis.Prover.Reasoning
open Gnosis.Verifier.Stream MemoryWorkflow
open Gnosis.Libraries.Memory (lookup)

structure Finished (s : HeapIR.State) (tr : Trace Word) (xs : Tape) (result : Word) where
  log : List Effects.Event
  last : HeapIR.State
  execution : HeapIR.Drives s tr xs log last result
  closed : last.phase = .closed
  consumed : last.pending = []

def consume (result : Word) (s : HeapIR.State) (tr : Trace Word) (xs : Tape) :
    Except String (Finished s tr xs result) :=
  match tr,xs with
  | .done w,[] => do
    if ok : w = result /\ s.phase = .closed /\ s.pending = [] then
      return .mk [] s (by rw [<- ok.1]; exact .done) ok.2.1 ok.2.2
    throw "wrong heap result, unclosed heap or unused replies"
  | .ask sym args k,e :: tail => do
    match step : HeapIR.respond s sym args with
    | none => throw s!"illegal heap or stream operation '{sym}'"
    | some r =>
      if same : e = Event.mk sym args r.value then
        let out <- consume result r.state (k r.value) tail
        return .mk (r.log.toList ++ out.log) out.last
          (by rw [same]; exact .ask step out.execution) out.closed out.consumed
      throw s!"wrong call or reply at '{sym}'"
  | .timeout,_ => .error "IR execution fuel exhausted"
  | _,_ => .error "IR fault or wrong tape length"

def Valid (m : IR.Module) (limit : Nat) (c : Case) (runs : List Tape) :=
  let cs := c.calls.getD []
  Schedule.Legal 0 cs /\ Schedule.Restored cs /\
  exists fuel xs log last, runs = [xs] /\
    HeapIR.Runs m limit c.input cs fuel xs log last (.w64 c.expected.toBitVec) /\
    last.phase = .closed /\ last.pending = []

def Fact (m : IR.Module) (limit : Nat) (c : Case) :=
  let cs := c.calls.getD []
  Schedule.Legal 0 cs /\ Schedule.Restored cs /\
  exists log h last,
    HeapIR.Executes m limit c.input cs log h c.expected /\ Effects.services log = cs /\
    (forall g d, (Memory.context []).Perm g -> (Memory.context h).Perm d ->
      Memory.Path limit [] g (Effects.allocations log) h d) /\
    Libraries.Api.Path (Mixed.Move limit) ([],Schedule.own (Schedule.initial 0)) log
      (h,Schedule.own last) /\ (forall id, lookup h id = none) /\
    (forall id, Schedule.own last (.buffer id) = none) /\
    (forall fd, Schedule.own last (.input fd) = none)

theorem fact {m limit c runs} (ok : Valid m limit c runs) : Fact m limit c := by
  let .intro legal (.intro restored (.intro fuel (.intro xs (.intro log (.intro last
    (.intro _ (.intro run (.intro closed consumed)))))))) := ok
  have pre := HeapIR.Drives.prefix run
  let .intro cs (.intro heap clean) := pre.resources
  rw [consumed,List.append_nil] at cs
  let .intro empty vectors := clean closed
  let .intro state (.intro _ (.intro stream (.intro _ final))) := legal.linear
  rw [<- cs] at stream
  have query := (Memory.path_iff (List.Perm.refl _) (List.Perm.refl _)).mp
    (heap _ _ (List.Perm.refl _) (List.Perm.refl _))
  refine .intro legal (.intro restored (.intro log (.intro last.heap (.intro state
    (.intro ?_ (.intro cs (.intro heap (.intro (Mixed.joint query stream) (.intro empty final)))))))))
  exact .intro fuel (.intro xs (.intro last (.intro run
    (.intro closed (.intro consumed (.intro rfl vectors))))))

def checkRow (m : IR.Module) (limit depth : Nat) : Ground.Check (Valid m limit) := fun c runs => do
  match onlyRun : runs with
  | [xs] =>
    let cs := c.calls.getD []
    let .up legal <- Schedule.checkRestored 0 cs
    let tr := IR.execute m HeapIR.entry [.w64 c.input.toBitVec] depth
    let out <- consume (.w64 c.expected.toBitVec) (HeapIR.start limit cs) tr xs
    return .up (.intro legal.1 (.intro legal.2 (.intro depth (.intro xs (.intro out.log
      (.intro out.last (.intro onlyRun (.intro out.execution (.intro out.closed out.consumed)))))))))
  | _ => throw "expected one heap run"

structure Checked (spec ir cert : String) where
  contract : Contract
  module : IR.Module
  packet : Packet
  expected : parseSpec spec = .ok contract
  decoded : HeapIR.decode ir = some module
  signature : Entry module HeapIR.entry .i64
  supplied : parsePacket "memory" cert = .ok packet
  evidence : Ground.Receipt contract.theory (Valid module contract.limit) packet

theorem Checked.guarantee {spec ir cert} (c : Checked spec ir cert) :
    parseSpec spec = .ok c.contract /\ HeapIR.decode ir = some c.module /\
    Entry c.module HeapIR.entry .i64 /\ parsePacket "memory" cert = .ok c.packet /\
    let p := Fact c.module c.contract.limit
    Ground.Supported (c.contract.theory.meaning p) c.contract.theory.claims /\
    exists e, List.Mem e c.contract.theory.atoms /\ p e.2 :=
  .intro c.expected (.intro c.decoded (.intro c.signature (.intro c.supplied
    (c.evidence.sound (fun _ _ h => fact h)))))

def check (spec ir cert : String) (fuel : Nat) : Except String (Checked spec ir cert) := do
  match expected : parseSpec spec, supplied : parsePacket "memory" cert with
  | .error msg,_ | _,.error msg => throw msg
  | .ok c,.ok pkt =>
    match dec : HeapIR.decode ir with
    | none => throw "invalid heap IR"
    | some m =>
      let .up sig <- checkEntry m HeapIR.entry .i64
      let checked <- Ground.checkPacket c.theory (checkRow m c.limit fuel) pkt
      return .mk c m pkt expected dec sig supplied checked

end Gnosis.Verifier.FileProof.Heap
