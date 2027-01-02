import Verifier.DevicePath
import Verifier.ApiSimulation

/-! Project a common loop schedule onto independently checked devices. -/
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

end Gnosis.Verifier.ApiTheory.Product
