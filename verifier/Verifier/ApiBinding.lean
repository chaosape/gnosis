import Verifier.ApiTheory

/-! A provider may rename operations and use more internal states. A
forward simulation must account for every transition, including errors.
An external stream binding checks only the declared ABI and retains a
behavioral premise. Neither mode establishes native conformance. -/
namespace Gnosis.Verifier.ApiTheory
open Gnosis.Libraries Gnosis.Language.Tokens

abbrev Names := List (Prod String String)

structure Mapping where
  -- Both lists point from provider names to specification names.
  operations : Names
  states : Names

def Mapping.state (m : Mapping) (s : String) := (m.states.lookup s).getD ""
def Mapping.name (m : Mapping) (s : String) := (m.operations.lookup s).getD ""
def Mapping.event (m : Mapping) (e : Event) : Event := {e with op := m.name e.op}
def Mapping.signature (m : Mapping) (o : Operation) : Operation := {o with name := m.name o.name}

def SameInterface (ops : List Operation) (m : Mapping) (api : Model) :=
  (m.operations.map Prod.fst).Perm (ops.map Operation.name) /\
  (m.operations.map Prod.snd).Perm (api.ops.map Operation.name) /\
  (ops.map m.signature).Perm api.ops

instance (ops : List Operation) (m : Mapping) (api : Model) : Decidable (SameInterface ops m api) := by
  unfold SameInterface
  infer_instance

structure Refines (impl : Model) (m : Mapping) (api : Model) : Prop where
  signatures : SameInterface impl.ops m api
  start : m.state impl.start = api.start
  transition : forall s e t, Step impl s e t -> Step api (m.state s) (m.event e) (m.state t)

variable {impl api : Model} {m : Mapping} {es : List Event} {s t : String}

theorem Refines.trace (ok : Refines impl m api) (h : Trace impl s es t) :
    Trace api (m.state s) (es.map m.event) (m.state t) := by
  induction h with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (ok.transition _ _ _ step) ih

theorem Refines.initial (ok : Refines impl m api) (h : Trace impl impl.start es t) :
    Trace api api.start (es.map m.event) (m.state t) := by
  rw [<- ok.start]
  exact ok.trace h

theorem Refines.safe {xs : List String} (ok : Refines impl m api) (inv : Safe api xs)
    (h : Trace impl impl.start es t) : List.Mem (m.state t) xs :=
  inv _ _ (ok.initial h)

theorem Refines.framed (ok : Refines impl m api) (h : Trace impl impl.start es t)
    (id : Nat) (f : Api.Store Nat String) (fresh : f id = none) :
    Api.Path (Local api id) (extend id api.start f) (es.map m.event)
      (extend id (m.state t) f) :=
  frame (ok.initial h) id f fresh

private def matchesEdge (m : Mapping) (e a : Edge) :=
  a.src == m.state e.src && a.event == m.event e.event && a.dst == m.state e.dst

private theorem simulation (ok : impl.edges.all fun e => api.edges.any (matchesEdge m e))
    (s : String) (e : Event) (t : String) (step : Step impl s e t) :
    Step api (m.state s) (m.event e) (m.state t) := by
  let .intro key hit := step
  let .intro a (.intro member found) := List.any_eq_true.mp (List.all_eq_true.mp ok _ hit)
  cases a with
  | mk k src ev dst =>
    simp only [matchesEdge, Bool.and_eq_true, beq_iff_eq] at found
    rw [found.1.1, found.1.2, found.2] at member
    exact .intro k member

private def bindings (target : Parser String) : Parser Names := do
  let ops <- declarations "bind" (do
    let src <- identifier
    expect "="
    return (<- target, src))
  if !(ops.map Prod.fst).Nodup || !(ops.map Prod.snd).Nodup then
    throw "duplicate operation binding"
  return ops

def parseMapping (api impl : Spec) := parseAll (do
  expect "namespace"
  if (<- qualified) != api.ns then throw "wrong API namespace"
  expect "provider"
  if (<- qualified) != impl.ns then throw "wrong provider namespace"
  let ops <- bindings identifier
  let states <- declarations "state" (do
    let concrete <- identifier
    expect "="
    let abstractState <- identifier
    if !api.states.contains abstractState then throw s!"unknown API state {abstractState}"
    return (concrete, abstractState))
  if !decide ((states.map Prod.fst).Perm impl.states) then
    throw "map every provider state exactly once"
  return Mapping.mk ops states)

structure Linked (api impl : Spec) (source : String) where
  mapping : Mapping
  parsed : parseMapping api impl source = .ok mapping
  proof : Refines impl.model mapping api.model

def link (a b : Spec) (text : String) : Except String (Linked a b text) := do
  match h : parseMapping a b text with
  | .error msg => throw msg
  | .ok m =>
    if sig : SameInterface b.model.ops m a.model then
      if init : m.state b.model.start = a.model.start then
        if ok : b.model.edges.all fun e => a.model.edges.any (matchesEdge m e) then
          return .mk m h (.mk sig init (simulation ok))
        let bad := b.model.edges.find? fun e => !(a.model.edges.any (matchesEdge m e))
        throw s!"provider step {(bad.map Edge.name).getD ""} has no matching API step"
      throw "initial states disagree"
    throw "operation bindings or signatures disagree"

def Scalar.ty : Scalar -> Language.Ty
  | .i32 => .i32
  | .i64 => .i64
  | .bit => .bool
  | .unit => .unit

def Value.encode : Value -> Language.Value
  | .small n => .i32 n
  | .large n => .i64 n
  | .bit b => .bool b
  | .unit => .unit

abbrev Table := List (Prod String Language.StreamOp)

def Signature (op : Operation) (target : Language.StreamOp) :=
  op.args.map Scalar.ty = target.signature.args /\ op.reply.ty = target.signature.result

def Compatible (table : Table) (op : Operation) : Bool :=
  match table.lookup op.name with
  | none => false
  | some target =>
    op.args.map Scalar.ty == target.signature.args && op.reply.ty == target.signature.result

def parseExternal (api : Spec) := parseAll (do
  expect "namespace"
  if (<- qualified) != api.ns then throw "wrong API namespace"
  expectWords "external Gnosis . Stream"
  let ops <- declarations "bind" (do
    let key <- identifier
    expect "="
    let name <- nextToken
    let some op := Language.StreamOp.all.find? (fun op => op.signature.name == name)
      | throw s!"unknown stream operation {name}"
    return (key, op))
  if !decide ((ops.map Prod.fst).Perm (api.model.ops.map Operation.name)) then
    throw "bind every API operation exactly once"
  if !(ops.map Prod.snd).Nodup then throw "duplicate stream operation"
  return ops)

structure External (api : Spec) (source : String) where
  table : Table
  parsed : parseExternal api source = .ok table
  signatures : forall op, List.Mem op api.model.ops ->
    exists target, table.lookup op.name = some target /\ Signature op target

def external (api : Spec) (source : String) : Except String (External api source) := do
  match h : parseExternal api source with
  | .error msg => throw msg
  | .ok table =>
    if ok : api.model.ops.all (Compatible table) then
      return .mk table h (by
        intro op member
        have good := List.all_eq_true.mp ok op member
        unfold Compatible at good
        cases found : table.lookup op.name with
        | none => rw [found] at good; contradiction
        | some target =>
          refine .intro target (.intro rfl ?_)
          simpa [Signature, found] using good)
    throw "stream operation signature mismatch"

variable {contract : Spec} {source : String}

def External.call (link : External contract source) (e : Event) : Option Language.StreamCall :=
  (link.table.lookup e.op).map (fun op => .mk op (e.args.map Value.encode) e.reply.encode)

theorem External.typed (link : External contract source) (ok : WellTyped contract.model)
    {e : Event} (step : Step contract.model s e t) :
    exists op, link.call e = some (.mk op (e.args.map Value.encode) e.reply.encode) /\
      Signature (.mk e.op (e.args.map Value.ty) e.reply.ty) op := by
  let .intro op (.intro h sig) := link.signatures _ (ApiTheory.typed ok step)
  exact .intro op (.intro (by unfold call; rw [h]; rfl) sig)

/-- Conformance is an explicit premise for an external implementation.
Each concrete reply, including failure, must have a matching step. -/
def External.Conforms {S : Type} (link : External contract source)
    (next : S -> Language.StreamCall -> S -> Prop) (rel : S -> String -> Prop) :=
  forall x a c y, rel x a -> next x c y ->
    exists e b, link.call e = some c /\ Step contract.model a e b /\ rel y b

theorem External.trace {S : Type} {next : S -> Language.StreamCall -> S -> Prop}
    {rel : S -> String -> Prop} (link : External contract source) (ok : link.Conforms next rel)
    {x y : S} {cs : List Language.StreamCall} (h : Api.Path next x cs y) (start : rel x s) :
    exists events last, events.map link.call = cs.map some /\
      Trace contract.model s events last /\ rel y last := by
  induction h generalizing s with
  | nil => exact .intro [] (.intro s (.intro rfl (.intro (.nil _) start)))
  | cons step _ ih =>
    let .intro e (.intro b (.intro call (.intro edge linked))) := ok _ _ _ _ start step
    let .intro events (.intro last (.intro same (.intro path done))) := ih linked
    exact .intro (e :: events) (.intro last
      (.intro (by simp only [List.map_cons, call, same]) (.intro (.cons edge path) done)))

end Gnosis.Verifier.ApiTheory
