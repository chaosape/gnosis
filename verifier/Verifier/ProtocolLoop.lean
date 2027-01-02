import Prover.LoopRule
import Verifier.ProtocolWindow
import Verifier.ProtocolFlow

namespace Gnosis.Verifier.Stream.ProtocolLoop
open Gnosis.Language Symbolic
open Gnosis.Prover.Reasoning
variable {p : Program} {d : Spec} {inv : Invariant} {site : LoopSite}

private def fixedSafety (d : Spec) (inv : Invariant) (chain : Helpers.ChainCheck)
    (noView : d.windows = none) : Except String (PLift (PoolSafety d)) := do
  if !inv.views.isEmpty || !d.observations.isEmpty then throw "readable prefixes require windows"
  match h : d.pool with
  | none =>
    if empty : d.uses = [] /\ inv.shapes = [] then
      return .up (by
        constructor
        . intro _ hc; rw [noView] at hc; contradiction
        . intro cap hc; rw [h] at hc; contradiction
        . intro cap hc; simp [Spec.storage,h,noView] at hc
        . intro cap hc; rw [h] at hc; contradiction
        . intro e _ _ _ _ _ _ u hu
          simp [Spec.via,empty.1] at hu)
    throw "helper cases and heap layouts require buffers"
  | some cap =>
    let .up first <- Pool.check cap [] d.before (inv.heap d.start)
    let .up all <- checkAll (frameEdge cap d inv chain) d.edges
    let .up replies <- checkAll (fun e : Edge =>
      Pool.checkReplies (d.permitted e.src) (inv.heap e.src) e.calls) d.edges
    let .up before <- Pool.outputValid d.before
    let .up outputs <- checkAll (fun e : Edge => Pool.outputValid e.calls) d.edges
    let .up after <- Pool.outputValid d.after
    let out := (d.after.filter Resource.memory).foldl Statement.IO.updateLayout (inv.heap d.stop)
    let .up last <- Pool.check cap (inv.heap d.stop) d.after out
    if clear : out.all Option.isNone then
      return .up (by
        constructor
        . intro _ hc; rw [noView] at hc; contradiction
        . intro n hn cs path
          rw [h] at hn
          cases hn
          exact Pool.clean ((first.append (poolPath all path)).append last) clear
        . intro _ _ e m cs path pre c tail split limit s past v answer
          have earlier := first.append (poolPath all path)
          let .intro t (.intro run shape) := earlier cap (Nat.le_refl _) {} rfl .zeros
          apply replies _ m pre c tail split s _ v answer
          rw [Statement.IO.pathLayout ((Resource.transfer_iff ..).mp past)]
          rw [Statement.IO.pathLayout (Pool.plain run)] at shape
          rw [List.filter_append, List.foldl_append, shape]
        . intro _ _ cs path
          exact (Pool.outputAppend (Pool.outputAppend before (poolOutput outputs path)) after).guarantee
        . intro e m cs path limit s pre
          have past := first.append (poolPath all path)
          let .intro t (.intro realized shape) := past cap (Nat.le_refl _) {} rfl .zeros
          apply (all e m).2
          rw [Statement.IO.pathLayout ((Resource.transfer_iff ..).mp pre)]
          rw [Statement.IO.pathLayout (Pool.plain realized)] at shape
          exact shape)
    throw "live buffers at return"

def poolSafety (d : Spec) (inv : Invariant) (chain : Helpers.ChainCheck) :
    Except String (PLift (PoolSafety d)) := do
  match hw : d.windows with
  | some cap =>
    if h : d.pool = none then
      return <- checkWindows d inv chain cap hw h
    throw "choose one buffer discipline"
  | none => return <- fixedSafety d inv chain hw

open Silent

def frameAt (w : World) (inv : Invariant) (env : EvalEnv) (x : String) :=
  extend w env (inv.atState x)

def Checked (p : Program) (d : Spec) (inv : Invariant) (site : LoopSite) (e : Edge) :=
  LoopGuard (inv.atState e.src) site.guard true /\
  Change p skip site.body (inv.atState e.src) (row (inv.layout e.dst) (fun k => counter k (d.counts e.calls k))) (d.events e)

def loop (site : LoopSite) : Stmt :=
  .whileDo site.guard site.body (.discard .unit)

def summary (d : Spec) (inv : Invariant) (site : LoopSite) : Summary :=
  .mk (loop site) (row (inv.layout d.start) (fun _ => .lit (.i32 0))) (inv.atState d.stop) [] []

theorem iterations (all : Every d.edges (Checked p d inv site))
    (stop : LoopGuard (inv.atState d.stop) site.guard false) {x : String} {cs : Calls} (run : Path d x cs d.stop)
    (w : World) (tail : EvalEnv) (n : Counts) (rest : Calls) :
    Iterates p site.guard site.body (frameAt (bindCount w n) inv tail x) (cs ++ rest)
      (frameAt (bindCount w (fun k => n k + d.counts cs k)) inv tail d.stop) rest := by
  generalize last : d.stop = z at run
  induction run generalizing n with
  | done =>
    rw [last] at stop
    simpa [Spec.counts,totals_nil,last,frameAt] using Iterates.done (p := p) (s := site.body)
      (stop (bindCount w n) tail rest)
  | @more a b c cs more step _ ih =>
    have h := all _ step
    simp only [List.append_assoc, Spec.counts, totals_append, <- Nat.add_assoc]
    refine Iterates.step (h.1 (bindCount w n) _ _) ?_ (ih (fun k => n k + d.counts cs k) last)
    have call := h.2 (localWorld (bindCount w n) tail (more ++ rest)) (empty ..)
    simp only [Spec.events_calls, fixed] at call
    rw [shift w tail (inv.layout b) n (d.counts cs)] at call
    exact call

theorem valid (all : Every d.edges (Checked p d inv site))
    (stop : LoopGuard (inv.atState d.stop) site.guard false)
    {cs : Calls} (run : Path d d.start cs d.stop) (w : World) (seg : w.segment = cs) :
    (summary d inv site).Valid p (bindCount w (d.counts cs)) := by
  refine .intro ?_ (by intro _ _ h; simp [summary] at h)
  intro tail rest _
  change Runs p (loop site) _ (w.segment ++ rest) _ _
  simp only [Summary.main,summary,seg,zero]
  have it := iterations all stop run w tail (fun _ => 0) rest
  simp only [Nat.zero_add] at it
  exact it.runs

def script (d : Spec) := trace d.before ++ .block :: trace d.after

theorem sound {t : Gnosis.Prover.Reasoning.Term} (cert : LoopRule.Proof t)
    {s : Stmt} {name : String} (typed : checkProgram p = .ok ())
    (covered : Statement.covers p)
    (entry : lookupFunction p p.entry = some (.mk p.entry [(name,.i32)] .i32 s))
    (ready : Live d) (resources : Lifetime d) (pool : PoolSafety d)
    (equations : Balanced d) (bytes : CompleteCopy d) (progress : Progress d)
    (all : Every d.edges (Checked p d inv site))
    (stop : LoopGuard (inv.atState d.stop) site.guard false)
    (outer : WordReturns p [(name,argc)] (summary d inv site) s (script d) d.status.expected) : Holds p d := by
  refine .mk ready resources pool equations bytes progress ?_
  intro argv cs size path
  let env := EvalEnv.mk [(name, .i32 (Int32.ofNat argv.words.length))]
  let w : World := {
    base := env, ints := fun _ => 0, longs := fun _ => 0, bits := fun _ => false,
    segment := cs, params := fun _ => Int32.ofNat argv.words.length}
  have arg : Assumes [(name,argc)] (bindCount w (d.counts cs)) := by
    have ok : 0 <= Int32.ofNat argv.words.length := by
      rw [Int32.le_iff_toInt_le,Int32.toInt_zero,Int32.toInt_ofNat_of_lt (by omega)]
      omega
    intro row mem
    cases mem with
    | head => simp [w,env,EvalEnv.lookup?,bindCount,argc,Term.val,parameter,ok]
    | tail _ m => cases m
  have run := LoopRule.apply cert arg all stop
    (fun edges h => valid edges h path w rfl) (outer _)
  rw [script,append, literal,calls,literal, <- List.append_assoc, Spec.counts, Result.word] at run
  let row := EntryCase.mk argv (d.before ++ cs ++ d.after) (d.status.code cs)
  have scope := (Statement.covers_iff p).mp covered _ (List.mem_of_find?_eq_some entry)
  let .intro n later := run.sound
  exact EntryCase.exactScript (row := row) (cs := []) (fuel := n) (s := {}) typed entry scope
    ((Statement.application (args := row.args) entry rfl _ _ _ {}).mpr (later n (Nat.le_refl _))) rfl

def checkEdge (p : Program) (rules : Helpers.Rules p) (d : Spec) (inv : Invariant) (site : LoopSite) (e : Edge) :
    Except String (PLift (Checked p d inv site e)) := do
  let .up ok <- (checkGuard (inv.atState e.src) site.guard true).mapError
    (fun msg => s!"guard must hold in state {e.src}: {msg}")
  let .up step <- (change p skip site.body (inv.atState e.src)
    (row (inv.layout e.dst) (fun k => counter k (d.counts e.calls k))) (d.events e)
    (rules.map Helpers.Rule.call)).mapError (fun msg => s!"edge {e.src} to {e.dst}: {msg}")
  return .up (.intro ok step)

def checkInvariant (d : Spec) (inv : Invariant) : Except String Unit := do
  if d.capacity.isNone && !inv.ownership.isEmpty then
    throw "owns requires a buffer declaration"
  for (state,cs) in inv.states do
    for (_,cell) in cs do
      if let .accumulated key := cell then
        if key == "count" then
          if let .constant _ := d.status then throw "count requires a counted result"
        else if (d.metrics.lookup key).isNone then throw s!"unknown measure {key} in {state}"
  for (_,offsets) in inv.offsets do
    for (key,_) in offsets do
      if !d.balances.any (fun b => b.lhs == key) then throw s!"offset for unknown balance {key}"
  return ()

def check {t : Gnosis.Prover.Reasoning.Term} (cert : LoopRule.Proof t)
    (typed : checkProgram p = .ok ()) (covered : Statement.covers p)
    {name : String} {s : Stmt}
    (entry : lookupFunction p p.entry = some (.mk p.entry [(name,.i32)] .i32 s))
    (d : Spec) (selector : Option String) (inv : Invariant) (rules : Helpers.Rules p) :
    Except String (PLift (Holds p d)) := do
  checkInvariant d inv
  let site <- selectLoop selector s
  let .up ready <- live d
  let .up stop <- (checkGuard (inv.atState d.stop) site.guard false).mapError
    (fun msg => s!"guard must be false at the final state: {msg}")
  let .up resources <- lifetime d inv
  let .up pool <- poolSafety d inv (Helpers.checkChain rules)
  let .up equations <- balance d inv
  let .up bytes <- flow d inv
  let .up progress <- checkProgress d inv
  let .up all <- checkAll (checkEdge p rules d inv site) d.edges
  let .up outer <- checkWord p [(name,argc)] (summary d inv site) s (script d) d.status (rules.map Helpers.Rule.call)
  return .up (sound cert typed covered entry ready resources pool equations bytes progress all stop outer)

end Gnosis.Verifier.Stream.ProtocolLoop
