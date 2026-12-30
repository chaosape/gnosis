import Verifier.ResourceInduction
import Verifier.SessionElimination
import Verifier.UniformAgreement

/-! Interpret the same closed plan proof with different cursor types.
A machine provides one transition and nonrecursive boundary predicates.
It must justify each protocol constructor even at unreachable indices. -/
namespace Gnosis.Verifier.Stream.Copy.ResourcePlan
open Protocol (Node)
open Gnosis.Libraries

structure Machine (X : Type) where
  point : X -> Object.Data
  injective : Function.Injective point
  step : Unit -> X -> X -> Prop
  start : Node -> X -> Prop
  finish : Node -> X -> X -> Prop

variable {X J : Type}

def Plan.means (m : Machine X) (b : J -> Node) (result : X -> Prop) :
    Plan J -> X -> Prop
  | .finish, x => result x
  | .tick p, x => exists y, m.step () x y /\ p.means m b result y
  | .child j p, x => m.start (b j) x /\
      forall y, m.finish (b j) x y -> p.means m b result y
  | .alt p r, x => p.means m b result x \/ r.means m b result x

def Plan.Valid (m : Machine X) (p : Plan J) (b : J -> Node) (a : Node) :=
  forall x, m.start a x -> p.means m b (m.finish a x) x

def noChild : Empty -> Node := fun i => nomatch i
def children (a b : Node) : Bool -> Node
  | false => a
  | true => b

structure Laws (m : Machine X) : Prop where
  emptyLaw : forall {a}, Protocol.Base false a -> emptyPlan.Valid m noChild a
  stopLaw : forall {a}, Protocol.Base true a -> stopPlan.Valid m noChild a
  emitLaw : forall {a b}, Protocol.Next false a b -> emitPlan.Valid m (fun _ => b) a
  faultLaw : forall {a b}, Protocol.Next true a b -> faultPlan.Valid m (fun _ => b) a
  joinLaw : forall {a b c}, Protocol.Join a b c -> joinPlan.Valid m (children b c) a

namespace Machine
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Horn (dataTy Code encode read)
open Subst
open Flow.Uniform (v0 v1 v2)
open ApiEmbedding (bits)

def label (_ : Unit) : Object.Data := .leaf
def script : Gnosis.Libraries.Control.Script Unit := .loop (.atom ())

variable {m : Machine X}

def code (m : Machine X) (x : X) := bits (m.point x)

def extras (m : Machine X) (other : LocalEvidence.Facts) : LocalEvidence.Facts
  | 12 => Flow.Uniform.Row m.step label m.point
  | 13 => fun d => exists a : Node, exists x, d = .pair a.code (code m x) /\ m.start a x
  | 14 => fun d => exists a : Node, exists x y, d = .pair a.code (.pair (code m x) (code m y)) /\ m.finish a x y
  | n => other n

def model (m : Machine X) (obs : Node -> Prop) (other : LocalEvidence.Facts) :=
  LocalEvidence.model (Protocol.extend obs (extras m other))

variable {obs : Node -> Prop} {other : LocalEvidence.Facts}

private theorem inj {x y : X} (h : code m x = code m y) : x = y :=
  m.injective (by
    simpa only [code, ApiEmbedding.roundTrip] using congrArg ApiEmbedding.unpack h)

variable {V : List Ty} {f : Subst V []}
  {a x y : Code V} {node : Node} {start now : X}

private def get (f : Subst V []) (t : Code V) := read (image f t)

private theorem raised (f : Subst V []) (v : Code []) (t : Code V) :
    get (push v f) (up t) = get f t := by
  rw [up, get, image_comp, push_wk]
  rfl

private theorem preAt (h : Forces (model m obs other) () f (pre a x))
    (eq : get f a = node.code) : exists u, get f x = code m u /\ m.start node u := by
  change exists b : Node, exists u, Bits.pair (get f a) (get f x) = .pair b.code (code m u) /\ m.start b u at h
  let .intro b (.intro u (.intro hit ok)) := h
  rw [eq] at hit
  rw [Protocol.code_injective (Bits.pair.inj hit).1]
  exact .intro u (.intro (Bits.pair.inj hit).2 ok)

private theorem postAt (h : Forces (model m obs other) () f (post a x y))
    (eq : get f a = node.code) (e : get f x = code m start) :
    exists u, get f y = code m u /\ m.finish node start u := by
  change exists b : Node, exists u v, Bits.pair (get f a) (.pair (get f x) (get f y)) =
    .pair b.code (.pair (code m u) (code m v)) /\ m.finish b u v at h
  let .intro b (.intro u (.intro v (.intro hit ok))) := h
  rw [eq, e] at hit
  have both := Bits.pair.inj (Bits.pair.inj hit).2
  rw [Protocol.code_injective (Bits.pair.inj hit).1, inj both.1]
  exact .intro v (.intro both.2 ok)

private theorem tickAt (h : m.step () start now) (l : get f x = code m start)
    (r : get f y = code m now) : Forces (model m obs other) () f (action x y) := by
  change Flow.Uniform.Row m.step label m.point
    (.pair .tip (.pair .tip (.pair (get f x) (get f y))))
  rw [l, r]
  exact .intro () (.intro start (.intro now (.intro h rfl)))

private theorem perform {b : J -> Code V} {children : J -> Node} (p : Plan J)
    (hb : forall i, get f (b i) = (children i).code) (ha : get f a = node.code)
    (hx : get f x = code m start) (hy : get f y = code m now)
    (h : p.means m children (m.finish node start) now) :
    Forces (model m obs other) () f (p.form b a x y) := by
  induction p generalizing V now with
  | finish =>
    change exists d : Node, exists u v, Bits.pair (get f a) (.pair (get f x) (get f y)) =
      .pair d.code (.pair (code m u) (code m v)) /\ m.finish d u v
    rw [ha, hx, hy]
    exact .intro node (.intro start (.intro now (.intro rfl h)))
  | alt _ _ l r =>
    rcases h with h | h
    . exact .inl (l hb ha hx hy h)
    . exact .inr (r hb ha hx hy h)
  | tick rest ih =>
    let .intro u (.intro step next) := h
    let t : Code [] := encode (code m u)
    have endEq : get (push t f) v0 = code m u := Horn.read_encode _
    refine .intro t (.intro (tickAt step ((raised ..).trans hy) endEq) ?_)
    exact ih (fun i => (raised ..).trans (hb i)) ((raised ..).trans ha)
      ((raised ..).trans hx) endEq next
  | child i rest ih =>
    refine .intro ?_ ?_
    . change exists d : Node, exists u, Bits.pair (get f (b i)) (get f y) = .pair d.code (code m u) /\ m.start d u
      rw [hb, hy]
      exact .intro _ (.intro _ (.intro rfl h.1))
    . intro _ _ t _ _ out
      let .intro u (.intro eq ok) := postAt out ((raised ..).trans (hb i)) ((raised ..).trans hy)
      exact ih (fun j => (raised ..).trans (hb j)) ((raised ..).trans ha)
        ((raised ..).trans hx) eq (h.2 u ok)

private theorem realizes {b : J -> Code V} {children : J -> Node} {p : Plan J}
    (h : p.Valid m children node) (ha : get f a = node.code)
    (hb : forall i, get f (b i) = (children i).code) :
    Forces (model m obs other) () f (planAt p b a) := by
  intro _ _ t _ _ input
  let .intro x (.intro eq ok) := preAt input ((raised ..).trans ha)
  exact perform p (fun i => (raised ..).trans (hb i)) ((raised ..).trans ha) eq eq (h x ok)

/-- One model discharges the plans at every index, even for protocol
edges whose child judgments have no derivation. -/
theorem localValidity (hLaws : Laws m) :
    Forces (model m obs other) () empty localLaws := by
  intro _ _ t
  refine .intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ ?_)))
  . intro _ _ h
    change Protocol.Observes (Protocol.Base false) (read t) at h
    let .intro a (.intro eq e) := h
    exact realizes (hLaws.emptyLaw e) eq (fun i => nomatch i)
  . intro _ _ h
    change Protocol.Observes (Protocol.Base true) (read t) at h
    let .intro a (.intro eq e) := h
    exact realizes (hLaws.stopLaw e) eq (fun i => nomatch i)
  . intro _ _ l _ _ h
    change Protocol.Allowed 2 (.pair (read t) (read l)) at h
    let .intro a (.intro b (.intro eq e)) := h
    let .intro one two := Bits.pair.inj eq
    exact realizes (hLaws.emitLaw e) one (fun _ => two)
  . intro _ _ l _ _ h
    change Protocol.Allowed 3 (.pair (read t) (read l)) at h
    let .intro a (.intro b (.intro eq e)) := h
    let .intro one two := Bits.pair.inj eq
    exact realizes (hLaws.faultLaw e) one (fun _ => two)
  . intro _ _ l _ _ r _ _ h
    change Protocol.Allowed 4 (.pair (read t) (.pair (read l) (read r))) at h
    let .intro a (.intro b (.intro c (.intro eq e))) := h
    let .intro one both := Bits.pair.inj eq
    let .intro left right := Bits.pair.inj both
    exact realizes (hLaws.joinLaw e) one (fun i => by cases i; exact left; exact right)

variable {n : Nat} {cs : Calls} {r : Result} {last : X}

structure Boundary (m : Machine X) (node : Node) (start last : X) : Prop where
  initial : m.start node start
  terminal : forall y, m.finish node start y -> m.step () y last

theorem boundaryValidity {z : Code V} (h : Boundary m node start last)
    (ha : get f a = node.code) (hx : get f x = code m start) (hz : get f z = code m last) :
    Forces (model m obs other) () f (boundary a x z) := by
  refine .intro ?_ ?_
  . change exists d : Node, exists u, Bits.pair (get f a) (get f x) = .pair d.code (code m u) /\
      m.start d u
    rw [ha, hx]
    exact .intro _ (.intro _ (.intro rfl h.initial))
  . intro _ _ t _ _ final
    let .intro y (.intro eq ok) := postAt final ((raised ..).trans ha) ((raised ..).trans hx)
    exact tickAt (h.terminal y ok) eq ((raised ..).trans hz)

/-- Both endpoints are quantified in the same R theorem as the session. -/
theorem travelFromSession {cap : Nat} (laws : Laws m)
    (ends : Boundary m (.session cap n cs r) start last) (h : Protocol.Admitted cap n cs r) :
    Flow.Run m.step script start last := by
  let t : Code [] := encode (Node.session cap n cs r).code
  let x : Code [] := encode (code m start)
  let z : Code [] := encode (code m last)
  have valid := entryProof.soundness (model m (fun _ => False) (fun _ _ => False)) () empty (by intro _ mem; cases mem)
  have premise := Protocol.Supported.extendTo h (extras m (fun _ _ => False))
  have session := premise.sound (fun _ _ fact => fact)
  change (Body.solution (model m (fun _ => False) (fun _ _ => False)) .least Protocol.block).holds ()
    (.atSlot (Protocol.slot .session) (value empty (encode (Node.session cap n cs r).code))) at session
  unfold value at session
  rw [Horn.image_encode] at session
  have proof := valid () trivial (localValidity laws) () trivial t () trivial x () trivial z
    () trivial session () trivial (boundaryValidity ends
      (Horn.read_encode _) (Horn.read_encode _) (Horn.read_encode _))
  refine Flow.Uniform.reflectAt (f := Protocol.withFacts (extras m (fun _ _ => False)))
    (s := script) (n := 12) m.injective (label := label) (fun _ _ => rfl) (fun _ hit => hit)
    (e := push z (push x (push t empty))) (a := encode (bits (script.code label)))
    (b := v1) (c := v0) proof ?_ (Horn.read_encode _) (Horn.read_encode _)
  rw [Horn.image_encode, Horn.read_encode]

end Machine
end Gnosis.Verifier.Stream.Copy.ResourcePlan
