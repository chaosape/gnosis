import Prover.GroundPair
import Verifier.RegistryLifetime
import Language.Resolution
import Language.Effects
import Verifier.MemoryWorkflow
import Verifier.ServiceContext

/-! One ordered execution for heap operations and stream calls.
The two resource components change independently. A live stream
buffer and an ML allocation have different identity spaces. -/
namespace Gnosis.Verifier.MemoryWorkflow.Mixed
open Gnosis.Language Gnosis.Language.Effects Gnosis.Verifier.Stream
open Gnosis.Libraries.Memory Gnosis.Prover.Reasoning
open Gnosis.Language.Tokens

abbrev Resources := Prod Heap Schedule.Context

def Move (limit : Nat) (x : Resources) (e : Effects.Event) (y : Resources) :=
  match e with
  | .memory (op,r) =>
    Memory.Transition limit x.1 (Memory.context x.1) op y.1 (Memory.context y.1) r /\ x.2 = y.2
  | .service c => x.1 = y.1 /\ Schedule.Linear x.2 c y.2

theorem joint {limit : Nat} {h t : Heap} {ss ts : Schedule.Context} {es : List Effects.Event}
    (heap : Allocator.TraceQuery limit h (allocations es) t)
    (stream : Libraries.Api.Path Schedule.Linear ss (services es) ts) :
    Libraries.Api.Path (Move limit) (h,ss) es (t,ts) := by
  rw [Allocator.trace_iff] at heap
  induction es generalizing h ss with
  | nil =>
    change some h = some t at heap
    cases heap
    cases stream
    exact .nil _
  | cons e rest ih =>
    cases e with
    | service c =>
      change Libraries.Api.Path _ _ (c :: services rest) _ at stream
      cases stream with
      | @cons _ mid _ _ _ step tail =>
        exact .cons (t := (h,mid)) (.intro rfl step) (ih heap tail)
    | memory r =>
      let .mk op rep := r
      change Allocator.replay limit h ((op,rep) :: allocations rest) = _ at heap
      let .intro u (.intro first later) := (Allocator.replay_cons ..).mp heap
      exact .cons (t := (u,ss)) (.intro ((Memory.transition_iff .rfl .rfl).mpr first) rfl)
        (ih later stream)

def start (body : Stmt) (x : String) (c : Case) :=
  initial Limits.payload body x c.input (c.calls.getD [])

def Holds (p : Program) (body : Stmt) (x : String) (limit : Nat) (c : Case) :=
  exists es h last,
    Returns p limit (start body x c) es c.expected h /\
    c.calls = some (services es) /\
    Schedule.Legal 0 (services es) /\
    (forall g d, (Memory.context []).Perm g -> (Memory.context h).Perm d ->
      Memory.Path limit [] g (allocations es) h d) /\
    Libraries.Api.Path (Move limit) ([],Schedule.own (Schedule.initial 0)) es (h,Schedule.own last) /\
    (forall id, lookup h id = none) /\
    (forall id, Schedule.own last (.buffer id) = none) /\
    (forall fd, Schedule.own last (.input fd) = none)

theorem sound {p : Program} {body : Stmt} {x : String} {limit : Nat} {c : Case}
    {es : List Effects.Event} {h : Heap} {calls : Calls}
    (given : c.calls = some calls) (legal : Schedule.Legal 0 calls)
    (run : Returns p limit (start body x c) es c.expected h)
    (clean : Memory.Source.Clean h) : Holds p body x limit c := by
  have agreed : services es = calls := by
    rw [run.trace.1]
    simp [start,initial,Control.pending,given]
  rw [<- agreed] at legal given
  have heap : Allocator.TraceQuery limit [] (allocations es) h := run.trace.2
  let .intro last (.intro _ (.intro stream (.intro _ closed))) := legal.linear
  exact .intro es (.intro h (.intro last (.intro run (.intro given (.intro legal
    (.intro (fun _ _ before after => (Memory.path_iff before after).mpr heap)
      (.intro (joint heap stream) (.intro (Memory.Source.cleanup clean) closed))))))))

def recovered (c : Case) := Schedule.Restored (c.calls.getD [])

def checkCase (p : Program) (body : Stmt) (x : String) (limit : Nat) :
    Ground.Oracle (fun c => Holds p body x limit c /\ recovered c) := fun c => do
  match given : c.calls with
  | none => throw "missing stream schedule"
  | some calls =>
    let .up legal <- Schedule.checkRestored 0 calls
    let result <- Effects.run p limit Limits.depth (start body x c)
    if right : result.value = c.expected then
      if clean : result.heap.all Option.isNone then
        return .up (.intro (sound given legal.1 (by rw [<- right]; exact result.derivation) clean)
          (by simpa [recovered,given] using legal.2))
      throw "live allocation at return"
    throw s!"expected {c.expected} for {c.input}, got {result.value}"

structure Verified (impl spec binding proof : String) where
  source : Program
  name : String
  parameter : String
  body : Stmt
  contract : Contract
  outline : Ground.Outline
  parsed : ML.parseProgram impl = .ok source
  typed : checkProgram source = .ok ()
  entry : lookupFunction source name = some (.mk name [(parameter,.i64)] .i64 body)
  reviewed : parseSpec spec = .ok contract
  linked : parseBinding contract binding = .ok (qualify source.moduleName name)
  submitted : parseProof contract proof = .ok outline
  positive : contract.theory.positiveClaim = true
  certificate : Ground.Certified contract.theory (Holds source body parameter contract.limit) outline
  registry : Ground.Supported (contract.theory.meaning fun c =>
    Holds source body parameter contract.limit c /\ recovered c) certificate.ctx

theorem Verified.resources {impl spec binding proof : String} (v : Verified impl spec binding proof) :
    Ground.Supported (v.contract.theory.meaning fun c =>
      Holds v.source v.body v.parameter v.contract.limit c /\ recovered c) v.contract.theory.claims :=
  v.certificate.paired v.registry

theorem Verified.program {impl spec binding proof : String} (v : Verified impl spec binding proof) :
    ML.parseProgram impl = .ok v.source /\ checkProgram v.source = .ok () /\
    lookupFunction v.source v.name = some (.mk v.name [(v.parameter,.i64)] .i64 v.body) /\
    Linking.Resolved v.source v.body /\
    parseSpec spec = .ok v.contract /\
    parseBinding v.contract binding = .ok (qualify v.source.moduleName v.name) /\
    parseProof v.contract proof = .ok v.outline /\
    let facts := Holds v.source v.body v.parameter v.contract.limit
    Ground.Supported (v.contract.theory.meaning facts) v.contract.theory.claims /\
    exists e, List.Mem e v.contract.theory.atoms /\ facts e.2 :=
  .intro v.parsed (.intro v.typed (.intro v.entry
    (.intro (Linking.resolved v.typed v.entry) (.intro v.reviewed (.intro v.linked
    (.intro v.submitted (.intro v.certificate.sound (v.certificate.witness v.positive))))))))

def verify (impl spec binding proof : String) (c : Contract) (h : parseSpec spec = .ok c) :
    Except String (Verified impl spec binding proof) := do
  match parsed : ML.parseProgram impl with
  | .error msg => throw msg
  | .ok p =>
    match typed : checkProgram p with
    | .error msg => throw msg
    | .ok () =>
      match link : parseBinding c binding, sub : parseProof c proof with
      | .error msg,_ | _,.error msg => throw msg
      | .ok name,.ok o =>
        let some fn := p.functions.find? (fun f => qualify p.moduleName f.name == name)
          | throw "wrong implementation entry"
        match found : lookupFunction p fn.name with
        | some (.mk key [(x,.i64)] .i64 body) =>
          if x == "_" || p.moduleName.isEmpty then throw "expected a namespace and named parameter"
          if named : key = fn.name then
            if eq : name = qualify p.moduleName fn.name then
              if pos : c.theory.positiveClaim then
                let .mk cert registry <- Ground.checkPair c.theory (checkCase p body x c.limit) o
                return .mk p fn.name x body c o parsed typed (by rw [named] at found; exact found)
                  h (by rw [eq] at link; exact link) sub pos cert registry
              throw "expected a positive memory claim"
          throw "wrong implementation entry"
        | _ => throw "expected a bound function of type i64 -> i64"

end Gnosis.Verifier.MemoryWorkflow.Mixed
