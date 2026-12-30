import Verifier.ControlInduction
import Verifier.SessionElimination

/-! Sound interpretation of one control induction. Only the pre/post
relations, the point and key encodings and the instruction semantics
are supplied by the client. No recursive path is a model premise. -/
namespace Gnosis.Verifier.Stream.Copy.ControlPlan
open Gnosis.Libraries Gnosis.Libraries.Control
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Horn (Code dataTy encode read)
open Horn.Algebra (pair)
open Protocol (Layer)
open Subst
open Flow.Uniform (v0 v1 v2 v3 v4 pack expand expanded liftData weaken openRaised)
open ApiEmbedding (bits)
open Protocol (Node)

structure Machine (A K X : Type) where
  key : K -> Bits
  key_inj : Function.Injective key
  point : X -> Object.Data
  point_inj : Function.Injective point
  step : A -> X -> X -> Prop
  start : Layer -> Node -> K -> X -> Prop
  finish : Layer -> Node -> K -> X -> Prop

variable {A K X J : Type} {d : Program A} {P : Plans d} {m : Machine A K X}

def means (m : Machine A K X) (b : J -> Node) (result : X -> Prop) :
    List (Piece A J) -> X -> Prop
  | [], x => result x
  | .block s :: ps, x => Flow.Uniform.Straight s /\
      exists y, Flow.Run m.step s x y /\ means m b result ps y
  | .child j i :: ps, x => exists k, m.start i (b j) k x /\
      forall y, m.finish i (b j) k y -> means m b result ps y

def Valid (m : Machine A K X) (rs : (i : Layer) -> Routes d J i) (b : J -> Node) (a : Node) :=
  forall i k x, m.start i a k x ->
    exists p, List.Mem p (rs i) /\ means m b (m.finish i a k) p.pieces x

def noChild : Empty -> Node := fun i => nomatch i
def children (a b : Node) : Bool -> Node
  | false => a
  | true => b

structure Laws (P : Plans d) (m : Machine A K X) : Prop where
  emptyLaw : forall {a}, Protocol.Base false a -> Valid m (P.base false) noChild a
  stopLaw : forall {a}, Protocol.Base true a -> Valid m (P.base true) noChild a
  emitLaw : forall {a b}, Protocol.Next false a b -> Valid m (P.next false) (fun _ => b) a
  faultLaw : forall {a b}, Protocol.Next true a b -> Valid m (P.next true) (fun _ => b) a
  joinLaw : forall {a b c}, Protocol.Join a b c -> Valid m P.join (children b c) a

def code (m : Machine A K X) (x : X) := bits (m.point x)

private def test (m : Machine A K X) (r : Node -> K -> X -> Prop) (v : Bits) :=
  exists a : Node, exists k x, v = .pair a.code (.pair (m.key k) (code m x)) /\ r a k x

def extras (d : Program A) (m : Machine A K X) (other : LocalEvidence.Facts) : LocalEvidence.Facts
  | 11 => Flow.Uniform.Row m.step d.label m.point
  | 20 => test m (m.start .drain)
  | 21 => test m (m.start .reads)
  | 22 => test m (m.start .input)
  | 23 => test m (m.start .inputs)
  | 24 => test m (m.start .session)
  | 30 => test m (m.finish .drain)
  | 31 => test m (m.finish .reads)
  | 32 => test m (m.finish .input)
  | 33 => test m (m.finish .inputs)
  | 34 => test m (m.finish .session)
  | n => other n

def model (d : Program A) (m : Machine A K X) (obs : Node -> Prop) (other : LocalEvidence.Facts) :=
  LocalEvidence.model (Protocol.extend obs (extras d m other))

variable {obs : Node -> Prop} {other : LocalEvidence.Facts}

variable {V : List Ty} {f : Subst V []} {l : Layer}
  {a k x : Code V} {node : Node} {key : K} {now : X}

private def get (f : Subst V []) (t : Code V) := read (image f t)

private theorem raised (f : Subst V []) (v : Code []) (t : Code V) :
    get (push v f) (liftData t) = get f t := by
  rw [liftData, get, image_comp, push_wk]
  rfl

private theorem preAt : Forces (model d m obs other) () f (pre l a k x) <->
    test m (m.start l) (.pair (get f a) (.pair (get f k) (get f x))) := by cases l <;> rfl

private theorem postAt : Forces (model d m obs other) () f (post l a k x) <->
    test m (m.finish l) (.pair (get f a) (.pair (get f k) (get f x))) := by cases l <;> rfl

private theorem recover (h : Forces (model d m obs other) () f (post l a k x))
    (eq : get f a = node.code) (e : get f k = m.key key) :
    exists u, get f x = code m u /\ m.finish l node key u := by
  let .intro b (.intro u (.intro v (.intro hit ok))) := postAt.mp h
  rw [eq, e] at hit
  have both := Bits.pair.inj (Bits.pair.inj hit).2
  rw [Protocol.code_injective (Bits.pair.inj hit).1, m.key_inj both.1]
  exact .intro v (.intro both.2 ok)

private theorem perform {b : J -> Code V} {children : J -> Node} (ps : List (Piece A J))
    (hb : forall i, get f (b i) = (children i).code) (ha : get f a = node.code)
    (hk : get f k = m.key key) (hx : get f x = code m now)
    (h : means m children (m.finish l node key) ps now) :
    Forces (model d m obs other) () f (form d l ps b a k x) := by
  induction ps generalizing V now with
  | nil =>
    apply postAt.mpr
    rw [ha, hk, hx]
    exact .intro _ (.intro _ (.intro _ (.intro rfl h)))
  | cons p ps ih =>
    cases p with
    | block s =>
      let .intro fixed (.intro y (.intro step next)) := h
      let t : Code [] := encode (code m y)
      have same : get (push t f) v0 = code m y := Horn.read_encode _
      refine .intro t (.intro ?_ ?_)
      . exact Flow.Uniform.expandAt (state := m.point) (fun _ hit => hit) fixed step
          ((raised ..).trans hx) same
      . exact ih (fun i => (raised ..).trans (hb i)) ((raised ..).trans ha)
          ((raised ..).trans hk) same next
    | child j i =>
      let .intro u (.intro ok next) := h
      let t : Code [] := encode (m.key u)
      have same : get (push t f) v0 = m.key u := Horn.read_encode _
      refine .intro t (.intro ?_ ?_)
      . apply preAt.mpr
        rw [raised, hb, same, raised, hx]
        exact .intro _ (.intro _ (.intro _ (.intro rfl ok)))
      . intro _ _ y _ _ out
        let .intro v (.intro eq fin) := recover out
          ((raised ..).trans ((raised ..).trans (hb j))) ((raised ..).trans same)
        exact ih (fun i => (raised ..).trans ((raised ..).trans (hb i)))
          ((raised ..).trans ((raised ..).trans ha)) ((raised ..).trans ((raised ..).trans hk))
          eq (next v fin)

private theorem chooseAt {b : J -> Code V} {rs : Routes d J l} {p : Route d J (d.script l)}
    (mem : List.Mem p rs) (h : Forces (model d m obs other) () f (form d l p.pieces b a k x)) :
    Forces (model d m obs other) () f (choices rs b a k x) := by
  induction mem with
  | head => exact .inl h
  | tail _ _ ih => exact .inr ih

private theorem realizes {b : J -> Code V} {children : J -> Node}
    {rs : (i : Layer) -> Routes d J i}
    (h : Valid m rs children node) (ha : get f a = node.code)
    (hb : forall i, get f (b i) = (children i).code) :
    Forces (model d m obs other) () f (localCase rs b a) := by
  have part (i : Layer) : Forces (model d m obs other) () f
      (.all dataTy (.all dataTy (.imp (pre i (liftData (liftData a)) v1 v0)
        (choices (rs i) (shift (shift b)) (liftData (liftData a)) v1 v0)))) := by
    intro _ _ t _ _ v _ _ input
    let .intro n (.intro u (.intro y (.intro eq ok))) := preAt.mp input
    rw [raised, raised, ha] at eq
    have same := Protocol.code_injective (Bits.pair.inj eq).1
    subst n
    let .intro p (.intro mem run) := h i u y ok
    have both := Bits.pair.inj (Bits.pair.inj eq).2
    exact chooseAt mem (perform _ (fun j => (raised ..).trans ((raised ..).trans (hb j)))
      ((raised ..).trans ((raised ..).trans ha)) both.1 both.2 run)
  exact .intro (part _) (.intro (part _) (.intro (part _) (.intro (part _) (part _))))

/-- One model discharges the plans at every index, even for protocol
edges whose child judgments have no derivation. -/
theorem localValidity (hLaws : Laws P m) :
    Forces (model d m obs other) () empty (localLaws P) := by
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

private theorem project (i : Layer) (h : Forces (model d m obs other) () f (inv d a)) :
    Forces (model d m obs other) () f (effect d i a) := by
  cases i
  . exact h.1
  . exact h.2.1
  . exact h.2.2.1
  . exact h.2.2.2.1
  . exact h.2.2.2.2

theorem reflectEffect (sep : Gnosis.Libraries.Execution.Separates d.label (d.script l))
    (ready : m.start l node key now)
    (effects : Forces (model d m obs other) () (push (encode node.code) empty) (effect d l v0)) :
    exists y, Flow.Run m.step (d.script l) now y /\ m.finish l node key y := by
  let t : Code [] := encode node.code
  let u : Code [] := encode (m.key key)
  let x : Code [] := encode (code m now)
  let e := push x (push u (push t empty))
  have input : Forces (model d m obs other) () e (pre l v2 v1 v0) := by
    apply preAt.mpr
    change test _ _ (.pair (read t) (.pair (read u) (read x)))
    unfold t u x
    rw [Horn.read_encode, Horn.read_encode, Horn.read_encode]
    exact .intro _ (.intro _ (.intro _ (.intro rfl ready)))
  let .intro v (.intro final hp) := effects () trivial u () trivial x () trivial input
  let .intro y (.intro eq ok) := recover final (node := node) (key := key)
    (Horn.read_encode _) (Horn.read_encode _)
  refine .intro y (.intro ?_ ok)
  refine Flow.Uniform.reflectAt (f := Protocol.extend obs (extras d m other)) (s := d.script l)
    (n := 11) m.point_inj (label := d.label) sep (fun _ hit => hit) (e := push v e)
    (a := encode (bits ((d.script l).code d.label))) (b := v1) (c := v0)
    hp ?_ (Horn.read_encode _) eq
  rw [Horn.image_encode, Horn.read_encode]

/-- From a ground R protocol proof and a local entry condition, obtain
a source path and a matching exit. The path is reflected only once. -/
theorem run (laws : Laws P m) (sep : Gnosis.Libraries.Execution.Separates d.label (d.script l))
    (h : Protocol.Proves node) (ready : m.start l node key now) :
    exists y, Flow.Run m.step (d.script l) now y /\ m.finish l node key y := by
  let t : Code [] := encode node.code
  have proof := (inductionProof P node.layer).soundness (model d m (fun _ => False) (fun _ _ => False)) () empty (by intro _ mem; cases mem)
  have premise := Protocol.Supported.extendTo h (extras d m (fun _ _ => False))
  have session := premise.sound (fun _ _ fact => fact)
  change (Body.solution (model d m (fun _ => False) (fun _ _ => False)) .least Protocol.block).holds ()
    (.atSlot (Protocol.slot node.layer) (value empty (encode node.code))) at session
  unfold value at session
  rw [Horn.image_encode] at session
  have effects : Forces (model d m (fun _ => False) (fun _ _ => False)) () (push t empty) (inv d v0) :=
    proof () trivial (localValidity laws) () trivial t () trivial session
  exact reflectEffect sep ready (project l effects)

end Gnosis.Verifier.Stream.Copy.ControlPlan
