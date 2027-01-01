import Verifier.ApiExecution

/-! Link arbitrary finite paths of an established loop to a finite
device. Match each protocol edge by a path of device operations. The
simulation is many-to-many and contains no program variable names. -/

namespace Gnosis.Verifier.ApiTheory
open Gnosis.Prover.Reasoning Gnosis.Verifier.Stream
open Gnosis.Language (StreamCall)

variable {api : Spec} {binding : String} {link : External api binding}

private theorem appendTrace {m : Model} {x y z : String} {a b : List Event}
    (first : Trace m x a y) (second : Trace m y b z) : Trace m x (a ++ b) z := by
  induction first with
  | nil => exact second
  | cons head _ ih => exact .cons head (ih second)

theorem External.prepend {cs tail : List StreamCall} {post : String -> Bool} {s : String}
    (first : link.pre cs post s = true)
    (next : forall t, post t = true -> link.Allows t tail) : link.Allows s (cs ++ tail) := by
  let .intro es (.intro u (.intro calls (.intro run good))) := (link.pre_iff ..).mp first
  let .intro more (.intro t (.intro rest last)) := next u good
  exact .intro (es ++ more) (.intro t (.intro (by simp [calls,rest]) (appendTrace run last)))

namespace Simulation

abbrev Relation := List (Prod String String)

def atState (r : Relation) (s t : String) := r.contains (s,t)

def valid (link : External api binding) (d : ProtocolLoop.Spec) (r : Relation)
    (pair : Prod String String) : Bool :=
  (pair.1 != d.stop || link.accepts pair.2 d.after) &&
    d.edges.all fun e => e.src != pair.1 || link.pre e.calls (atState r e.dst) pair.2

/-- The relation is only a proposal. Recheck both initiation and
closure on the final candidate before relying on it. -/
def test (link : External api binding) (d : ProtocolLoop.Spec) (r : Relation) :=
  link.pre d.before (atState r d.start) api.model.start && r.all (valid link d r)

def prune (ok : Relation -> Prod String String -> Bool) : Nat -> Relation -> Relation
  | 0, r => r
  | n+1, r =>
    let next := r.filter (ok r)
    if next.length == r.length then r else prune ok n next

def propose (link : External api binding) (d : ProtocolLoop.Spec) :=
  let names := (d.start :: d.stop :: d.edges.map ProtocolLoop.Edge.src).eraseDups
  let pairs := names.flatMap fun s => api.states.map fun t => (s,t)
  prune (valid link d) pairs.length pairs

def AllowsLoop (link : External api binding) (d : ProtocolLoop.Spec) :=
  forall cs, ProtocolLoop.Path d d.start cs d.stop ->
    link.Allows api.model.start (d.before ++ cs ++ d.after)

variable {d : ProtocolLoop.Spec} {r : Relation}

private theorem suffix (ok : r.all (valid link d r) = true)
    {s t u : String} {cs : List StreamCall} (path : ProtocolLoop.Path d s cs u)
    (finish : u = d.stop) (h : atState r s t = true) :
    link.Allows t (cs ++ d.after) := by
  induction path generalizing t with
  | @done state =>
    have edge := (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp ok _ (List.contains_iff_mem.mp h))).1
    have endOk : link.accepts t d.after = true := by simpa [finish] using edge
    exact (link.accepts_iff ..).mp endOk
  | @more x y z calls tail step _ ih =>
    have all := (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp ok _ (List.contains_iff_mem.mp h))).2
    have edge : link.pre calls (atState r y) t = true := by
      simpa using List.all_eq_true.mp all (.mk x calls y) step
    rw [List.append_assoc]
    exact External.prepend edge (fun _ h => ih finish h)

theorem sound (pass : test link d r = true) : AllowsLoop link d := by
  let .intro start closed := Bool.and_eq_true_iff.mp pass
  intro cs path
  rw [List.append_assoc]
  exact External.prepend start (fun _ h => suffix closed path rfl h)

def check (link : External api binding) (d : ProtocolLoop.Spec) :
    Except String (PLift (AllowsLoop link d)) := do
  let n := api.model.edges.length
  let p := (d.edges.length + 2) * api.states.length
  let calls := d.before.length + d.after.length +
    d.edges.foldl (fun count e => count + e.calls.length) 0
  let cost := (p+1)^2 * (calls+d.edges.length+1) * (n+1) * (p+n+link.table.length+1)
  if cost > 16 * Limits.payload then throw "API simulation budget exceeded"
  if ok : test link d (propose link d) then return .up (sound ok)
  throw "no closed API simulation for the loop"

end Simulation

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
