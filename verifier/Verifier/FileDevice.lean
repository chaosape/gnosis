import Verifier.DevicePath
import Prover.Premises

/-! Check the service projection of the very same premises as the file
certificate. Each device owns distinct operations and must be used.
The heap ABI and initial argument probes have separate interpretations. -/
namespace Gnosis.Verifier.FileProof.Devices
open Gnosis.Prover.Reasoning Gnosis.Verifier.Stream ApiTheory.Product

variable {A D : Type} {t : Ground.Theory A} {rel : A -> D -> Prop}
    {pkt : Ground.Packet D} {r : Ground.Receipt t rel pkt} {ds : List Device}
    {calls : A -> Calls} {p : A -> Prop}

def Joint (ds : List Device) (calls : A -> Calls) (p : A -> Prop) (a : A) :=
  p a /\ Together ds (calls a)

structure Routed (r : Ground.Receipt t rel pkt) (ds : List Device)
    (calls : A -> Calls) (p q : A -> Prop) : Prop where
  nonempty : ds = [] -> False
  namespaces : (ds.map fun d => d.checked.contract.ns).Nodup
  disjoint : (ds.flatMap fun d => d.link.table.map Prod.snd).Nodup
  selected : Ground.Supported (t.meaning (fun a => p a /\ q a)) r.ctx
  active : ds.all (fun d => r.ctx.any (uses t calls d)) = true

def route (r : Ground.Receipt t rel pkt) (ds : List Device)
    (calls : A -> Calls) (p q : A -> Prop) (checkFact : (a : A) -> Except String (PLift (q a)))
    (lift : forall a d, rel a d -> p a) :
    Except String (PLift (Routed r ds calls p q)) := do
  if present : ds.isEmpty = false then
    if names : (ds.map fun d => d.checked.contract.ns).Nodup then
      if unique : (ds.flatMap fun d => d.link.table.map Prod.snd).Nodup then
        let .up joint <- ApiTheory.extendFacts (P := p) (Q := q)
          t (fun a _ => checkFact a) r.ctx (r.selected.support lift)
        if active : ds.all fun d => r.ctx.any (uses t calls d) then
          return .up (.mk (by intro eq; rw [eq] at present; contradiction) names unique joint active)
        throw "each device needs an established execution that uses it"
      throw "overlapping API operation bindings"
    throw "duplicate API namespace"
  throw "expected at least one device"

abbrev Linked (r : Ground.Receipt t rel pkt) (ds : List Device)
    (calls : A -> Calls) (p : A -> Prop) :=
  Routed r ds calls p (fun a => Together ds (calls a))

/-- All R claims hold with the device paths inside each case. For
every supplied device at least one established case invokes it. -/
theorem Linked.guarantee (link : Linked r ds calls p) :
    Ground.Supported (t.meaning (Joint ds calls p)) t.claims /\
    forall d, List.Mem d ds ->
      exists e, List.Mem e t.atoms /\ Joint ds calls p e.2 /\
        exists c, List.Mem c (calls e.2) /\ owns d c = true :=
  .intro (r.trees.transfer link.selected) (fun _ mem => invocation link.selected link.active mem)

def check (r : Ground.Receipt t rel pkt) (ds : List Device)
    (calls : A -> Calls) (p : A -> Prop) (lift : forall a d, rel a d -> p a) :
    Except String (PLift (Linked r ds calls p)) :=
  route r ds calls p (fun a => Together ds (calls a)) (fun a => checkPath ds (calls a)) lift

end Gnosis.Verifier.FileProof.Devices
