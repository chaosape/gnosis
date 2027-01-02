import Verifier.ApiSchedules
import Verifier.ProtocolBase

/-! Check every finite protocol path against one device. -/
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

end Gnosis.Verifier.ApiTheory
