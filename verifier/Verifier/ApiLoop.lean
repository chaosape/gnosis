import Verifier.ApiExecution
import Verifier.ApiSimulation

/-! Link arbitrary finite paths of an established loop to a finite
device. Match each protocol edge by a path of device operations. The
simulation is many-to-many and contains no program variable names. -/

namespace Gnosis.Verifier.ApiTheory
open Gnosis.Prover.Reasoning Gnosis.Verifier.Stream
open Gnosis.Language (StreamCall)

variable {api : Spec} {binding : String} {link : External api binding}

def LoopExecution (p : Language.Program) (ir : String) (d : ProtocolLoop.Spec) :=
  forall (argv : Libraries.Arguments.View) cs, argv.words.length + 1 < 2^31 ->
    ProtocolLoop.Path d d.start cs d.stop ->
      File.Included ir p.entry argv.words.length
        (Compiler.Machine.events (d.before ++ cs ++ d.after)) (.w32 (d.status.code cs).toBitVec)

theorem loopFile {p : Language.Program} {ir : String} {d : ProtocolLoop.Spec}
    (transfer : File.Transfers p ir) (h : ProtocolLoop.Holds p d) : LoopExecution p ir d := by
  intro argv cs size path
  let .intro bound enough := (h.run argv cs size path).2
  exact transfer _ _ _ (.intro bound (fun _ k => (enough _ k).2.1))

def LoopAgreement (link : External api binding) (p : Language.Program) (ir : String)
    (d : ProtocolLoop.Spec) :=
  ProtocolLoop.Holds p d /\ LoopExecution p ir d /\ Simulation.AllowsLoop link d

def AllLoops (link : External api binding) (p : Language.Program) (ir : String)
    (plan : Option ProtocolLoop.Contract) :=
  forall t, plan = some t ->
    Ground.Supported (t.meaning (LoopAgreement link p ir)) t.claims /\
    exists e, List.Mem e t.atoms /\ LoopAgreement link p ir e.2

def certifyLoops {p : Language.Program} {ir : String}
    (link : External api binding) (transfer : File.Transfers p ir) :
    {plan : Option ProtocolLoop.Contract} -> {o : Option ProtocolLoop.Outline} ->
    ProtocolLoop.Certified p plan o -> Except String (PLift (AllLoops link p ir plan))
  | _, _, .empty => .ok (.up (fun _ h => nomatch h))
  | some t, some o, .proved pos _ _ cert => do
    let .up extended <- extendFacts (P := ProtocolLoop.Holds p)
      (Q := fun d => LoopExecution p ir d /\ Simulation.AllowsLoop link d)
      t (fun d h => do
        let .up accepts <- Simulation.check link d
        return .up (.intro (loopFile transfer h) accepts)) cert.ctx cert.known
    return .up (by
      intro t' same
      cases same
      let derivation : Ground.Certified t (LoopAgreement link p ir) o.proof :=
        .mk cert.lib cert.ctx extended cert.proofs
      exact .intro derivation.sound (derivation.witness pos))

/-- Both sections refer to the same parsed source, supplied IR and
device binding. No additional behavior is assumed of the runtime. -/
structure LinkedProgram {impl spec mapping proof : String}
    (v : Executions.Verified impl spec mapping proof)
    (link : External api binding) (ir : String) : Prop where
  executions : ProgramLink v link ir
  loops : AllLoops link v.source ir v.contract.loops

def checkProgramLink {impl spec mapping proof : String}
    (v : Executions.Verified impl spec mapping proof) (link : External api binding)
    (ir : String) (out : v.emit = .ok ir) : Except String (PLift (LinkedProgram v link ir)) := do
  let .up entries <- connect v link ir out
  have transfer : File.Transfers v.source ir := by
    let .intro _ (.intro _ entry) := v.entry
    exact File.transfer out entry
  let .up loops <- certifyLoops link transfer v.loops
  return .up (.mk entries loops)

end Gnosis.Verifier.ApiTheory
