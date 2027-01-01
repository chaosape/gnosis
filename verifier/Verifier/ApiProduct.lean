import Verifier.ApiLoop

/-! A product of independent finite devices. Each call has exactly
one owner. The other devices keep their states at that position in
the common history. Initial argument probes are checked separately. -/
namespace Gnosis.Verifier.ApiTheory.Product
open Gnosis.Language (StreamCall)
open Gnosis.Verifier.Stream
open Gnosis.Prover.Reasoning

structure Device where
  specification : String
  proof : String
  binding : String
  checked : Verified specification proof
  link : External checked.contract binding

def device (s b p : String) : Except String Device := do
  let v <- verify s p
  return .mk s p b v (<- external v.contract b)

def start (d : Device) := d.checked.contract.model.start
def owns (d : Device) (c : StreamCall) := d.link.table.any (fun e => e.2 == c.op)
def routed (ds : List Device) (c : StreamCall) := (ds.filter fun d => owns d c).length == 1

def Allows (d : Device) (s : String) (cs : Calls) :=
  d.link.Allows s (cs.filter (owns d))

def Local (d : Device) (s : String) (c : StreamCall) (t : String) :=
  if owns d c then
    exists e, d.link.call e = some c /\ Step d.checked.contract.model s e t
  else s = t

inductive Update (c : StreamCall) : List Device -> List String -> List String -> Prop where
  | nil : Update c [] [] []
  | cons {d ds s ss t ts} : Local d s c t -> Update c ds ss ts ->
      Update c (d :: ds) (s :: ss) (t :: ts)

def Move (ds : List Device) (ss : List String) (c : StreamCall) (ts : List String) :=
  routed ds c = true /\ Update c ds ss ts

def Together (ds : List Device) (cs : Calls) :=
  exists last, Libraries.Api.Path (Move ds) (ds.map start) cs last

variable {ds : List Device} {d : Device} {c : StreamCall} {cs : Calls} {s : String}

private theorem advance (ok : Allows d s (c :: cs)) :
    exists t, Local d s c t /\ Allows d t cs := by
  unfold Allows at ok
  cases hit : owns d c with
  | false =>
    rw [List.filter_cons, hit] at ok
    exact .intro s (.intro (by simp [Local,hit]) ok)
  | true =>
    rw [List.filter_cons, hit] at ok
    let .intro es (.intro u (.intro same path)) := ok
    cases path with
    | nil => contradiction
    | @cons _ t _ e tail step rest =>
      simp at same
      exact .intro t (.intro (by rw [Local,ite_eq_left hit]; exact .intro e (.intro same.1 step))
        (.intro tail (.intro u (.intro same.2 rest))))

private inductive Ready (cs : Calls) : List Device -> List String -> Prop where
  | nil : Ready cs [] []
  | cons {d s ds ss} : Allows d s cs -> Ready cs ds ss -> Ready cs (d :: ds) (s :: ss)

private theorem advanceAll {ss : List String} (ok : Ready (c :: cs) ds ss) :
    exists ts, Update c ds ss ts /\ Ready cs ds ts := by
  induction ok with
  | nil => exact .intro [] (.intro .nil .nil)
  | cons h _ ih =>
    let .intro t (.intro a b) := advance h
    let .intro ts (.intro x y) := ih
    exact .intro (t :: ts) (.intro (.cons a x) (.cons b y))

theorem interleave (routes : cs.all (routed ds) = true)
    (localPaths : Symbolic.Every ds (fun d => Allows d (start d) cs)) :
    Together ds cs := by
  have ready : Ready cs ds (ds.map start) := by
    clear routes
    induction ds with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (localPaths _ (.head _)) (ih (fun _ m => localPaths _ (.tail _ m)))
  clear localPaths
  unfold Together
  generalize ds.map start = ss at *
  induction cs generalizing ss with
  | nil => exact .intro _ (.nil _)
  | cons c cs ih =>
    let .intro step rest := Bool.and_eq_true_iff.mp routes
    let .intro ts (.intro update post) := advanceAll ready
    let .intro last path := ih rest _ post
    exact .intro last (.cons (.intro step update) path)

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

def checkPath (ds : List Device) (cs : Calls) : Except String (PLift (Together ds cs)) := do
  if routes : cs.all (routed ds) then
    let .up paths <- Symbolic.checkAll (q := fun d => Allows d (start d) cs) (fun d => do
      let calls := cs.filter (owns d)
      let n := d.checked.contract.model.edges.length
      if calls.length * (n+1) * (n+d.link.table.length+1) > Limits.payload then
        throw "API path budget exceeded"
      if hit : d.link.accepts (start d) calls then
        return .up ((d.link.accepts_iff ..).mp hit)
      throw s!"no matching service path in {d.checked.contract.ns}") ds
    return .up (interleave routes paths)
  throw "each service call must belong to exactly one API"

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

private def used (t : EntryCase.Theory) (d : Device) (e : Prod String Form) : Bool :=
  match e.2 with
  | .atom i => match t.atoms[i]? with
    | some (_,f) => f.calls.any (owns d)
    | none => false
  | _ => false

structure Checked (v : Executions.Verified impl spec mapping proof)
    (ds : List Device) (ir : String) : Prop where
  emitted : v.emit = .ok ir
  distinct : (ds.flatMap fun d => d.link.table.map Prod.snd).Nodup
  multiple : 2 <= ds.length
  premises : Ground.Supported (v.contract.theory.meaning (Entry ds v.source ir)) v.evidence.ctx
  active : ds.all (fun d => v.evidence.ctx.any (used v.contract.theory d)) = true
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
  let .intro e (.intro hit act) := List.any_eq_true.mp (List.all_eq_true.mp ok.active d mem)
  have h := ok.premises e hit
  unfold used at act
  split at act
  . rename_i i eq
    rw [eq] at h
    change Ground.Theory.meaning _ _ i at h
    unfold Ground.Theory.meaning at h
    split at act
    . rename_i k a ix
      rw [ix] at h
      exact .intro (k,a) (.intro (List.mem_of_getElem? ix) (.intro h (List.any_eq_true.mp act)))
    . contradiction
  . contradiction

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
      if active : ds.all fun d => v.evidence.ctx.any (used v.contract.theory d) then
        let .up loops <- cycles ds transfer v.loops
        return .up (.mk out unique several more active loops)
      throw "each device needs an established execution that uses it"
    throw "overlapping API operation bindings"
  throw "expected at least two device bindings"

end Gnosis.Verifier.ApiTheory.Product
