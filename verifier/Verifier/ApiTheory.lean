import Verifier.EntryCase
import Libraries.Api.Frame

/-! Finite device theories. Edges label operations and replies. No edge
can be used as an inference rule, and closure must cover every reply. -/
namespace Gnosis.Verifier.ApiTheory
open Gnosis.Libraries
open Gnosis.Language.Tokens Gnosis.Prover.Reasoning Stream.EntryCase

inductive Scalar where
  | i32 | i64 | bit | unit
  deriving DecidableEq

inductive Value where
  | small (n : Int32)
  | large (n : Int64)
  | bit (b : Bool)
  | unit
  deriving DecidableEq

def Value.ty : Value -> Scalar
  | .small _ => .i32
  | .large _ => .i64
  | .bit _ => .bit
  | .unit => .unit

structure Operation where
  name : String
  args : List Scalar
  reply : Scalar
  deriving DecidableEq

structure Event where
  op : String
  args : List Value
  reply : Value
  deriving DecidableEq

structure Edge where
  name : String
  src : String
  event : Event
  dst : String
  deriving DecidableEq

structure Model where
  ops : List Operation
  start : String
  edges : List Edge

def Typed (m : Model) (e : Event) :=
  List.Mem (Operation.mk e.op (e.args.map Value.ty) e.reply.ty) m.ops

def Step (m : Model) (s : String) (e : Event) (t : String) :=
  exists k, List.Mem (Edge.mk k s e t) m.edges

abbrev Trace (m : Model) := Api.Path (Step m)
def WellTyped (m : Model) := forall e, List.Mem e m.edges -> Typed m e.event

theorem typed {m : Model} {s t : String} {e : Event} (ok : WellTyped m)
    (step : Step m s e t) : Typed m e :=
  let .intro _ member := step
  ok _ member

def own (id : Nat) (s : String) : Api.Store Nat String := fun j =>
  if j = id then some s else none

/-- One exclusive device state and an arbitrary disjoint frame. -/
def Local (m : Model) (id : Nat) :=
  Api.Framed (Api.Store.pcm Nat String) (own id) (Step m)

def extend (id : Nat) (s : String) (f : Api.Store Nat String) : Api.Store Nat String :=
  fun j => (own id s j).or (f j)

theorem frame {m : Model} {s t : String} {es : List Event}
    (path : Trace m s es t) (id : Nat) (f : Api.Store Nat String) (fresh : f id = none) :
    Api.Path (Local m id) (extend id s f) es (extend id t f) := by
  have join (x : String) : Api.Store.Join (own id x) f (extend id x f) := by
    intro j
    refine .intro ?_ rfl
    by_cases h : j = id
    . exact .inr (by rw [h]; exact fresh)
    . exact .inl (by simp [own,h])
  induction path with
  | nil => exact .nil _
  | @cons a b c e _ step _ ih =>
    exact .cons (.intro a (.intro b (.intro f (.intro step (.intro (join a) (join b)))))) ih

def Safe (m : Model) (xs : List String) :=
  forall es t, Trace m m.start es t -> List.Mem t xs

def Preserves (xs : List String) (e : Edge) :=
  !xs.contains e.src || xs.contains e.dst

theorem invariant {m : Model} {xs : List String}
    (base : List.Mem m.start xs) (closed : m.edges.all (Preserves xs) = true) :
    Safe m xs := by
  have go {s es t} (run : Trace m s es t) (mem : List.Mem s xs) : List.Mem t xs := by
    induction run with
    | nil => exact mem
    | cons step _ ih =>
      let .intro name hit := step
      have ok := List.all_eq_true.mp closed _ hit
      apply ih
      simp [Preserves] at ok
      exact ok.resolve_left (fun no => no mem)
  exact fun _ _ path => go path base

inductive Fact where
  | safe (states : List String)
  | path (names : List String) (target : String)

def follows (m : Model) : String -> List String -> String -> Prop
  | s,[],t => s = t
  | s,k :: ks,t => exists e u, List.Mem (Edge.mk k s e u) m.edges /\ follows m u ks t

theorem follows.trace {m : Model} {s t : String} {ns : List String} (h : follows m s ns t) :
    exists es, Trace m s es t := by
  induction ns generalizing s with
  | nil => simp [follows] at h; subst t; exact .intro [] (.nil _)
  | cons k ks ih =>
    let .intro e (.intro u (.intro edge tail)) := h
    let .intro es walk := ih tail
    exact .intro (e :: es) (.cons (.intro k edge) walk)

def run (m : Model) (s : String) : (ns : List String) ->
    Except String {t : String // follows m s ns t}
  | [] => pure (.mk s rfl)
  | k :: ks => do
    match hit : m.edges.find? (fun e => e.name == k && e.src == s) with
    | none => throw s!"cannot take {k} in {s}"
    | some e =>
      have h := List.find?_some hit
      have mem := List.mem_of_find?_eq_some hit
      let .mk t rest <- run m e.dst ks
      have eq := Bool.and_eq_true_iff.mp h
      return .mk t (.intro e.event (.intro e.dst (.intro (by rw [<- eq_of_beq eq.1,<- eq_of_beq eq.2]; exact mem) rest)))

def Holds (m : Model) : Fact -> Prop
  | .safe xs => Safe m xs
  | .path ns t => follows m m.start ns t

def checkFact (m : Model) : Ground.Oracle (Holds m)
  | .safe xs => do
    if base : xs.contains m.start then
      if closed : m.edges.all (Preserves xs) then return .up (invariant (List.contains_iff_mem.mp base) closed)
      throw "state invariant omits a successor"
    throw "state invariant omits the initial state"
  | .path ns t => do
    let .mk u step <- run m m.start ns
    if h : u = t then return .up (by rw [<- h]; exact step)
    throw "wrong final state"

structure Spec where
  states : List String
  ns : String
  model : Model
  theory : Ground.Theory Fact

def sort : Parser Scalar := do
  match <- nextToken with
  | "i32" => return .i32
  | "i64" => return .i64
  | "bool" => return .bit
  | "unit" => return .unit
  | _ => throw "unsupported API type"

def value : Scalar -> Parser Value
  | .i32 => do return .small (Int32.ofInt (<- number 32))
  | .i64 => do return .large (Int64.ofInt (<- number 64))
  | .bit => do
    if <- accept "true" then return .bit true
    expect "false"
    return .bit false
  | .unit => do expect "unit"; return .unit

def parseSpec := parseAll (do
  expect "namespace"
  let ns <- qualified
  expect "api"
  let states <- items identifier
  if !decide states.Nodup then throw "duplicate state"
  let state : Parser String := do
    let x <- identifier
    if !states.contains x then throw s!"unknown state {x}"
    return x
  expect "initial"
  let first <- state
  let ops <- declarations "operation" (do
    let k <- identifier
    expect ":"
    let args <- items sort
    expectWords "->"
    return Operation.mk k args (<- sort))
  if !decide (ops.map Operation.name).Nodup then throw "duplicate operation"
  let edges <- declarations "step" (do
    let k <- identifier
    expect ":"
    let s <- state
    let op <- identifier
    let some decl := ops.find? (fun d => d.name == op) | throw s!"unknown operation {op}"
    let args <- decl.args.mapM value
    expect "="
    let result <- value decl.reply
    expect "to"
    return Edge.mk k s (.mk op args result) (<- state))
  if !decide (edges.map Edge.name).Nodup then throw "duplicate edge"
  let facts <- declarations "def" (do
    let k <- ReasoningProof.ident
    expect "="
    if <- accept "invariant" then return (k,Fact.safe (<- items state))
    expect "path"
    let walk <- items identifier
    expect "to"
    return (k,Fact.path walk (<- state)))
  let claims <- declarations "ensures" (do
    let k <- identifier
    expect ":"
    return (k, <- ReasoningProof.formula (facts.map Prod.fst)))
  expect "end"
  let theory : Ground.Theory Fact := .mk facts claims
  if !theory.positiveClaim then throw "expected a positive API claim"
  return Spec.mk states ns (.mk ops first edges) theory)

def parseProof (c : Spec) := parseAll (do
  expect "namespace"
  if (<- qualified) != c.ns then throw "wrong API namespace"
  proofSection (c.theory.atoms.map Prod.fst) "api")

structure Verified (spec proof : String) where
  contract : Spec
  outline : Ground.Outline
  parsed : parseSpec spec = .ok contract
  submitted : parseProof contract proof = .ok outline
  typed : WellTyped contract.model
  certificate : Ground.Certified contract.theory (Holds contract.model) outline

theorem Verified.claims {spec proof : String} (v : Verified spec proof) :
    Ground.Supported (v.contract.theory.meaning (Holds v.contract.model))
      v.contract.theory.claims := v.certificate.sound

def verify (spec proof : String) : Except String (Verified spec proof) := do
  match h : parseSpec spec with
  | .error m => throw m
  | .ok c =>
    match k : parseProof c proof with
    | .error m => throw m
    | .ok o =>
      if ok : c.model.edges.all (fun edge => c.model.ops.contains
          (.mk edge.event.op (edge.event.args.map Value.ty) edge.event.reply.ty)) then
        let cert <- Ground.check c.theory (checkFact c.model) o
        return .mk c o h k (fun e mem => by
          exact List.contains_iff_mem.mp (List.all_eq_true.mp ok e mem)) cert
      throw "operation type mismatch"

end Gnosis.Verifier.ApiTheory
