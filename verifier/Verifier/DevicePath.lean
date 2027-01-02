import Verifier.ApiSchedules
import Verifier.SymbolicPaths
import Verifier.Limits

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

def uses {A : Type} (t : Ground.Theory A) (calls : A -> Calls) (d : Device) (e : Prod String Form) : Bool :=
  match e.2 with
  | .atom i => match t.atoms[i]? with
    | some (_,f) => (calls f).any (owns d)
    | none => false
  | _ => false

theorem invocation {A : Type} {t : Ground.Theory A} {calls : A -> Calls}
    {p : A -> Prop} {ctx : Context}
    (known : Ground.Supported (t.meaning p) ctx)
    (active : ds.all (fun d => ctx.any (uses t calls d)) = true) (mem : List.Mem d ds) :
    exists e, List.Mem e t.atoms /\ p e.2 /\
      exists c, List.Mem c (calls e.2) /\ owns d c = true := by
  let .intro e (.intro hit act) := List.any_eq_true.mp (List.all_eq_true.mp active d mem)
  have h := known e hit
  unfold uses at act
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

end Gnosis.Verifier.ApiTheory.Product
