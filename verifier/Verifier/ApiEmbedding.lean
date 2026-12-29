import Libraries.Api.Adequacy
import Logic.Reasoning.Higher.Horn.Model

/-! The SL sequent { [] ; [] |- p.i d } for a positive API family.
Compile the definitions themselves, independently of a proof of the
query. Calls share one least fixed point in higher-order R. -/

namespace Gnosis.Verifier.ApiEmbedding

open Gnosis.Libraries
open Gnosis.Libraries.Object (U Data)
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Logic.Reasoning.BinderTrial
open Logic.Reasoning.Higher
open Logic.Reasoning.Higher.Subst
open Logic.Reasoning.Higher.Horn (Code dataTy selfSlot encode read observe)
open Logic.Reasoning.Higher.Horn.Algebra (pair)
open FixedPoints

variable {S : Api.Slots} {G : Api.Scope} {V : List Ty}

def bits : Data -> Bits
  | .leaf => .tip
  | .fork a b => .pair (bits a) (bits b)

def unpack : Bits -> Data
  | .tip => .leaf
  | .pair a b => .fork (unpack a) (unpack b)

theorem roundTrip (d : Data) : unpack (bits d) = d := by
  induction d <;> simp [bits, unpack, *]

abbrev Label (s : Api.Slots) := Slot s [U]

def labels : (s : Api.Slots) -> List (Label s)
  | [] => []
  | g :: s =>
    match g with
    | [.base 0] => .here :: (labels s).map Slot.there
    | _ => (labels s).map Slot.there

theorem listed (i : Label S) : List.Mem i (labels S) := by
  induction S with
  | nil => cases i
  | cons g s ih =>
    cases i with
    | here => exact .head _
    | there j =>
      have mem := List.mem_map.mpr
        (show exists z, List.Mem z (labels s) /\ Slot.there (b := g) z = .there j from
          .intro j (.intro (ih j) rfl))
      unfold labels
      split
      . exact .tail _ mem
      . exact mem

def index : {s : Api.Slots} -> Label s -> Bits
  | _, .here => .tip
  | _, .there i => .pair .tip (index i)

theorem index_inj {i j : Label S} (h : index i = index j) : i = j := by
  induction S with
  | nil => cases i
  | cons g s ih =>
    cases i <;> cases j <;> simp only [index, Bits.pair.injEq, reduceCtorEq] at *
    exact congrArg Slot.there (ih h.2)

abbrev Args (G : Api.Scope) (V : List Ty) :=
  Logic.HigherOrder.Var G U -> Code V

def term (e : Args G V) : Api.Expr G -> Code V
  | .var i => e i
  | .leaf => Horn.emptyTree
  | .fork a b => pair (term e a) (term e b)

def more (e : Args G V) : Args (U :: G) (dataTy :: V)
  | .here => .var (.head dataTy)
  | .there i => image (wk dataTy) (e i)

def tag (i : Label S) (x : Code V) : Code V := pair (encode (index i)) x

abbrev Rule (V : List Ty) := Body [dataTy] V

def impossible : Rule V :=
  .eq (encode Bits.tip) (encode (Bits.pair .tip .tip))

def compile : {G : Api.Scope} -> {V : List Ty} -> Api.Body S G -> Args G V -> Rule V
  | _, _, .yes, _ => .eq Horn.emptyTree Horn.emptyTree
  | _, _, .no, _ => impossible
  | _, _, .equal a b, e => .eq (term e a) (term e b)
  | _, _, .both a b, e => .both (compile a e) (compile b e)
  | _, _, .either a b, e => .either (compile a e) (compile b e)
  | _, _, .someValue a, e => .ex dataTy (compile a (more e))
  | _, _, .call i a, e => .call selfSlot (tag i (term e a))

def arg : Args [U] [dataTy,dataTy]
  | .here => .var (.head dataTy)
  | .there i => nomatch i

def dispatch (p : Api.Program S) : List (Label S) -> Rule [dataTy]
  | [] => impossible
  | i :: is => .either
      (.ex dataTy (.both (.eq (.var (.tail dataTy (.head dataTy)))
        (tag i (.var (.head dataTy)))) (compile (p.body i) arg)))
      (dispatch p is)

def block (p : Api.Program S) : Block [dataTy] :=
  .cons (dispatch p (labels S)) .nil

def query (p : Api.Program S) (i : Label S) (x : Code V) : Formula V :=
  .fix .least (block p) selfSlot (tag i x)

def sequent (p : Api.Program S) (i : Label S) (d : Data) : Formula [] :=
  query p i (encode (bits d))

variable {p : Api.Program S}

def Ground (f : Subst V []) (e : Args G V) (r : Api.Inputs G) :=
  forall i, image f (e i) = encode (bits (r i))

theorem groundTerm {f : Subst V []} {e : Args G V} {r : Api.Inputs G}
    (g : Ground f e r) (x : Api.Expr G) :
    image f (term e x) = encode (bits (x.get r)) := by
  induction x with
  | var i => exact g i
  | leaf => rfl
  | fork a b ia ib =>
    change pair (image f (term e a)) (image f (term e b)) = _
    rw [ia, ib]; rfl

def instanceOf (p : Api.Program S) (b : Rule V) (f : Subst V []) :=
  (b.fill (point .least (block p))).sub f

abbrev Proved (a : Formula []) := Derives .free [] a

theorem witness (b : Rule (dataTy :: V)) (f : Subst V []) (x : Code [])
    (h : Proved (instanceOf p b (push x f))) :
    Proved (instanceOf p (.ex dataTy b) f) := by
  refine .exI _ _ x ?_
  change Proved (Formula.openAt x ((b.fill (point .least (block p))).sub (lift dataTy f)))
  unfold Formula.openAt
  rw [Formula.sub_comp]
  have eq : Assignment.comp (inst x) (lift dataTy f) = push x f := by
    rw [show inst x = push x (Assignment.identity []) by funext s i; cases i <;> rfl, push_lift]
    congr 1
    funext s i
    exact image_id _
  rw [eq]
  exact h

theorem introduce {i : Label S} {d : Data}
    (h : forall {V} (f : Subst V []) (e : Args [U] V), Ground f e (Api.single d) ->
      Proved (instanceOf p (compile (p.body i) e) f)) :
    Proved (sequent p i d) := by
  let t : Code [] := encode (bits d)
  apply Derives.fold
  suffices gen : forall l : List (Label S), List.Mem i l ->
      Proved (instanceOf p (dispatch p l) (push (tag i t) empty)) from gen _ (listed i)
  intro l hit
  induction hit with
  | head =>
    apply Derives.inl
    apply witness _ _ t
    apply Derives.pair
    . change Proved (.eq (tag i t)
        (pair (image (push t (push (tag i t) empty)) (encode (index i))) t))
      rw [Horn.image_encode]
      exact .same _ _
    . apply h
      intro j
      cases j with
      | here => rfl
      | there k => cases k
  | tail _ _ ih => exact .inr _ _ ih

theorem ofRun {r : Api.Inputs G} {b : Api.Body S G} (run : Api.Run p r b)
    (f : Subst V []) (e : Args G V) (g : Ground f e r) :
    Proved (instanceOf p (compile b e) f) := by
  induction run generalizing V with
  | yes => exact .same _ _
  | equal eq =>
    simp only [instanceOf, compile, Body.fill, Formula.sub, groundTerm g, eq]
    exact .same _ _
  | both _ _ ha hb => exact .pair _ _ (ha f e g) (hb f e g)
  | left _ ha => exact .inl _ _ (ha f e g)
  | right _ ha => exact .inr _ _ (ha f e g)
  | witness d _ ha =>
    apply witness _ _ (encode (bits d))
    apply ha
    intro j
    cases j with
    | here => rfl
    | there k => rw [more, image_comp, push_wk]; exact g k
  | @call _ _ i x _ ha =>
    change Proved (.fix .least (block p) selfSlot
      (pair (image f (encode (index i))) (image f (term e x))))
    rw [Horn.image_encode, groundTerm g]
    exact introduce ha

def packed (i : Label S) (d : Data) : Bits := .pair (index i) (bits d)

def accepted (p : Api.Program S) (x : Bits) : Prop :=
  exists i d, x = packed i d /\ Api.Holds p i d

def test (p : Api.Program S) : Input [] [dataTy] -> Prop
  | .atSlot (.head _) x => accepted p (observe x)
  | .atSlot (.tail _ i) _ => nomatch i

def invAt (M : Model []) (p : Api.Program S) : Relation M.frame (Input [] [dataTy]) :=
  { holds := fun _ x => test p x
    future := fun _ h => h }

abbrev inv (p : Api.Program S) := invAt trivialModel p

variable {M : Model []} {w : World M}

def input (f : Subst V []) (e : Args G V) : Api.Inputs G :=
  fun i => unpack (read (image f (e i)))

theorem readTerm (f : Subst V []) (e : Args G V) (x : Api.Expr G) :
    unpack (read (image f (term e x))) = x.get (input f e) := by
  induction x with
  | var i => rfl
  | leaf => rfl
  | fork a b ha hb =>
    change Data.fork (unpack (read (image f (term e a)))) (unpack (read (image f (term e b)))) = _
    rw [ha, hb]; rfl

theorem readTag (f : Subst V []) (i : Label S) (t : Code V) :
    read (image f (tag i t)) = .pair (index i) (read (image f t)) := by
  change Bits.pair (read (image f (encode (index i)))) (read (image f t)) = _
  rw [Horn.image_encode, Horn.read_encode]

theorem different (p : Api.Program S) (f : Subst V [])
    (h : Body.holds M (invAt M p) w f impossible) : False := by
  have e := congrArg observe (show value f (encode Bits.tip) =
    value f (encode (Bits.pair .tip .tip)) from h)
  change read (image f (encode Bits.tip)) =
    read (image f (encode (Bits.pair .tip .tip))) at e
  rw [Horn.image_encode, Horn.image_encode, Horn.read_encode, Horn.read_encode] at e
  contradiction

theorem decode {i : Label S} {x : Bits} (h : accepted p (.pair (index i) x)) :
    Api.Holds p i (unpack x) := by
  let .intro j (.intro d (.intro eq ok)) := h
  let .intro lab argEq := Bits.pair.inj eq
  rw [index_inj lab, argEq, roundTrip]
  exact ok

theorem reflectBody (b : Api.Body S G) (f : Subst V []) (e : Args G V)
    (h : Body.holds M (invAt M p) w f (compile b e)) :
    Api.Run p (input f e) b := by
  induction b generalizing V with
  | yes => exact .yes
  | no => exact False.elim (different p f h)
  | equal a b =>
    have obs := congrArg observe (show value f (term e a) = value f (term e b) from h)
    apply Api.Run.equal
    rw [<- readTerm, <- readTerm]
    exact congrArg unpack obs
  | both _ _ ha hb => exact .both (ha f e h.1) (hb f e h.2)
  | either _ _ ha hb => exact h.elim (fun a => .left (ha f e a)) (fun b => .right (hb f e b))
  | someValue b ih =>
    change exists a : Code [], Body.holds M (invAt M p) w (push a f) (compile b (more e)) at h
    let .intro a hit := h
    have ih' := ih (push a f) (more e) hit
    have eq : input (push a f) (more e) = Api.bind (input f e) (unpack (read a)) := by
      funext i
      cases i with
      | here => rfl
      | there k => rw [input, more, image_comp, push_wk]; rfl
    rw [eq] at ih'
    exact .witness _ ih'
  | call i x =>
    have a : accepted p (read (image f (tag i (term e x)))) := h
    rw [readTag] at a
    apply Api.Run.call
    rw [<- readTerm]
    exact decode a

theorem bits_unpack (x : Bits) : bits (unpack x) = x := by
  induction x <;> simp [unpack, bits, *]

theorem dispatch_closed (l : List (Label S)) (x : Code [])
    (h : Body.holds M (invAt M p) w (push x empty) (dispatch p l)) :
    accepted p (read x) := by
  induction l with
  | nil => exact False.elim (different p _ h)
  | cons i is ih =>
    cases h with
    | inr t => exact ih t
    | inl t =>
      let .intro y (.intro eq ok) := t
      let f := push y (push x (empty : Subst [] []))
      have key : read x = read (image f (tag i (.var (.head dataTy)))) :=
        congrArg observe (show value f (.var (.tail dataTy (.head dataTy))) =
          value f (tag i (.var (.head dataTy))) from eq)
      rw [readTag] at key
      refine .intro i (.intro (unpack (read y)) (.intro ?_ ?_))
      . rw [packed, bits_unpack]; exact key
      . have single : Api.single (unpack (read y)) = input f arg := by
          funext j
          cases j with
          | here => rfl
          | there k => cases k
        rw [Api.Holds, single]
        exact reflectBody _ _ _ ok

theorem invariantClosedAt (M : Model []) (p : Api.Program S) :
    Below ((Body.operator M (block p)).step (invAt M p)) (invAt M p) := by
  intro w key
  cases key with
  | atSlot j x =>
    cases j with
    | tail _ v => cases v
    | head =>
      induction x using Quotient.inductionOn with
      | _ t => exact fun h => dispatch_closed (labels S) t h

theorem invariantClosed (p : Api.Program S) :
    Below ((Body.operator trivialModel (block p)).step (inv p)) (inv p) :=
  invariantClosedAt trivialModel p

/-- API bodies consult no external relation symbols. Reflect their
queries even under other validated assumptions and existential binders. -/
theorem reflectAt {i : Label S} {f : Subst V []} {t : Code V}
    (h : Forces M w f (query p i t)) : Api.Holds p i (unpack (read (image f t))) := by
  have a : accepted p (read (image f (tag i t))) :=
    (Body.operator M (block p)).inductionRule (invAt M p)
      (invariantClosedAt M p) w (.atSlot selfSlot (value f (tag i t))) h
  rw [readTag] at a
  exact decode a

theorem reflectGround {i : Label S} {d : Data} (h : Forces M w empty (sequent p i d)) :
    Api.Holds p i d := by
  have a := reflectAt (p := p) (i := i) (t := encode (bits d)) h
  simpa only [Horn.image_encode, Horn.read_encode, roundTrip] using a

theorem reflect {i : Label S} {d : Data} (h : Proved (sequent p i d)) : Api.Holds p i d :=
  reflectGround (h.soundness trivialModel () empty (by intro _ j; cases j))

theorem sequent_iff (p : Api.Program S) (i : Label S) (d : Data) :
    Proved (sequent p i d) <-> Api.Provable p i d :=
  (Iff.intro reflect (fun h => introduce (fun f e g => ofRun h f e g))).trans (Api.adequate ..).symm

end Gnosis.Verifier.ApiEmbedding
