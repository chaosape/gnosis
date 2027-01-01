import Verifier.PointerBytes

/-! Execution of the registry's generated C fragment on the byte image.
A null link ends the walk before the id load. A missing object, a short
header, an uninitialized local or a dereference of null is a fault,
distinct from the explicit abort for an unknown token. -/
namespace Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.C
open Gnosis.Runtime.Registry Gnosis.Runtime.Registry.Unlink Gnosis.Language

inductive Error where
  | fault
  | abort
  | timeout
  deriving DecidableEq

structure Frame where
  heap : Image
  link : Location := none
  saved : Option Nat := none

def get (h : Image) (loc : Location) : Except Error Cell :=
  match inspect h loc with
  | some v => .ok v
  | none => .error .fault

def deref (p : Nat) : Except Error Location :=
  if p = 0 then .error .fault else .ok (some p)

def guard (h : Image) (loc : Location) (token : Nat) : Guard -> Except Error Bool
  | .present => do return (<- get h loc).2 != 0
  | .different => do
    let p <- deref (<- get h loc).2
    return (<- get h p).1 != token
  | .both l r => do
    if <- guard h loc token l then guard h loc token r else return false

def walk (h : Image) (token : Nat) (test : Guard) : Nat -> Location -> Except Error Location
  | 0, _ => .error .timeout
  | n+1, loc => do
    if <- guard h loc token test then
      walk h token test n (<- deref (<- get h loc).2)
    else return loc

def execute (token fuel : Nat) (f : Frame) : Unlink.Instruction -> Except Error Frame
  | .walk test => do return {f with link := <- walk f.heap token test fuel f.link}
  | .requireLink => do
    if (<- get f.heap f.link).2 = 0 then throw .abort
    return f
  | .save => do return {f with saved := some (<- get f.heap f.link).2}
  | .replace => do
    let some p := f.saved | throw .fault
    let next := (<- get f.heap (<- deref p)).2
    let _ <- get f.heap f.link
    return {f with heap := fun j =>
      if j = f.link then (f.heap j).map (storeNext next) else f.heap j}
  | .retire => do
    let some p := f.saved | throw .fault
    let loc <- deref p
    let _ <- get f.heap loc
    return {f with heap := fun j => if j = loc then none else f.heap j}

def run (code : List Unlink.Instruction) (h : Image) (token fuel : Nat) : Except Error Image := do
  return (<- code.foldlM (execute token fuel) {heap := h}).heap

variable {a : Layout} {s t : State} {h : Image} {token fuel owner limit : Nat}
  {loc : Location} {u : Update} {xs : Chain} {c : StreamCall}

private theorem field {v : Cell} (ok : inspect h loc = some v) : get h loc = .ok v := by
  simp [get,ok]

private theorem guardHit {p k q : Nat} (nonzero : Not (p = 0))
    (src : inspect h loc = some (owner,p)) (dst : inspect h (some p) = some (k,q)) :
    guard h loc token condition = .ok (k != token) := by
  simp [condition,guard,field src,field dst,deref,nonzero,Except.bind,bind,pure,Except.pure]

private theorem guardNull (src : inspect h loc = some (owner,0)) :
    guard h loc token condition = .ok false := by
  simp [condition,guard,field src,Except.bind,bind,pure,Except.pure]

theorem search (found : find (inspect h) token fuel loc = some u) :
    walk h token condition fuel loc = .ok u.link /\ Not (u.victim = 0) /\
    inspect h u.link = some (u.owner,u.victim) /\
    inspect h (some u.victim) = some (token,u.successor) := by
  induction fuel generalizing loc with
  | zero => contradiction
  | succ n ih =>
    cases src : inspect h loc with
    | none => simp [find,src] at found
    | some pair =>
      let .mk o p := pair
      by_cases z : p = 0
      . simp [find,src,z] at found
      cases dst : inspect h (some p) with
      | none => simp [find,src,z,dst] at found
      | some node =>
        let .mk k q := node
        have test := guardHit (token := token) z src dst
        by_cases same : token = k
        . subst k
          simp [find,src,z,dst] at found
          subst u
          exact .intro (by simp [walk,test,bind,Except.bind,pure,Except.pure])
            (.intro z (.intro src dst))
        . simp [find,src,z,dst,same] at found
          have later := ih found
          refine .intro ?_ later.2
          rw [walk]
          simp [test,Ne.symm same,field src,deref,z,bind,Except.bind,later.1]

theorem missing (path : Models a (inspect h) loc owner xs)
    (gone : lookup token xs = none) :
    exists j k, walk h token condition (xs.length+1) loc = .ok j /\
      inspect h j = some (k,0) := by
  induction xs generalizing loc owner with
  | nil =>
    have data := path.first
    exact .intro loc (.intro owner (.intro
      (by simp [walk,guardNull data,bind,Except.bind,pure,Except.pure]) data))
  | cons pair xs ih =>
    let .mk i b := pair
    by_cases eq : token = i
    . simp [lookup,eq] at gone
    rw [lookup,ite_eq_right eq] at gone
    let .intro j (.intro k (.intro later hit)) := ih path.2.2 gone
    have nonzero := Nat.ne_of_gt path.2.1
    have test := guardHit (token := token) nonzero path.1 path.2.2.first
    refine .intro j (.intro k (.intro ?_ hit))
    rw [List.length_cons, walk]
    simp [test,Ne.symm eq,field path.1,deref,nonzero,bind,Except.bind,later]

theorem abort (path : Models a (inspect h) none 0 s.nodes)
    (gone : lookup token s.nodes = none) :
    run body h token (s.nodes.length+1) = .error .abort := by
  let .intro j (.intro k (.intro stop hit)) := missing path gone
  simp [run,body,List.foldlM_cons,execute,stop,field hit,bind,Except.bind,pure,Except.pure,
    throw]
  rfl

private theorem afterStore (_src : inspect h u.link = some (u.owner,u.victim))
    (dst : inspect h (some u.victim) = some (token,u.successor)) (ne : Not (u.link = some u.victim)) :
    get (fun j => if j = u.link then (h j).map (storeNext u.successor) else h j)
      (some u.victim) = .ok (token,u.successor) := by
  apply field
  simpa [inspect,Ne.symm ne] using dst

theorem release_ok {out : Image}
    (completed : release h token fuel = some (u,out))
    (ok : Released a s t token h u out) :
    run body h token fuel = .ok out := by
  simp only [release,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
    Prod.mk.injEq] at completed
  let .intro update (.intro found (.intro eq image)) := completed
  subst update
  subst out
  let .intro walkOk (.intro nz (.intro src dst)) := search found
  have ne : Not (u.link = some u.victim) := by
    intro eq
    let .intro x (.intro y (.intro _ (.intro wrote _))) := ok.update
    rw [eq,ok.dead] at wrote
    contradiction
  have live := afterStore src dst ne
  simp [run,body,List.foldlM_cons,execute,walkOk,field src,field dst,nz,deref,
    bind,Except.bind,pure,Except.pure,live]
  rfl

theorem free (ok : Placed a s) (image : Models a (inspect h) none 0 s.nodes)
    (move : step limit s (.free token) = some (c,t)) :
    exists u out, run body h token s.nodes.length = .ok out /\
      Released a s t token h u out /\ run body out token (t.nodes.length+1) = .error .abort := by
  let .intro u (.intro out (.intro done released)) := Bytes.free ok image move
  exact .intro u (.intro out (.intro (release_ok done released)
    (.intro released (abort released.chain released.retired))))

end Gnosis.Verifier.Stream.WindowAdapter.Linked.Physical.Links.Bytes.C
