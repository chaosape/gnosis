import Verifier.InstructionBlock
import Verifier.SessionLogic

/-! Control plans describe a single protocol edge. A route must parse
as the actual control script, with recursive calls at the indicated
subscripts. Each child receives an explicit key for its local parameters.
Its continuation must work for every point meeting its postcondition. -/
namespace Gnosis.Verifier.Stream.Copy.ControlPlan
open Gnosis.Libraries Gnosis.Libraries.Control
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Horn (Code dataTy encode read)
open Horn.Algebra (pair)
open Protocol (Layer)
open Subst
open Flow.Uniform (v0 v1 v2 v3 v4 pack expand expanded liftData weaken openRaised)
open ApiEmbedding (bits)

structure Program (A : Type) where
  label : A -> Object.Data
  script : Layer -> Script A

inductive Piece (A J : Type) where
  | block (s : Script A)
  | child (j : J) (i : Layer)

variable {A J : Type} {d : Program A} {V W : List Ty} {l : Layer}

def Piece.script (d : Program A) : Piece A J -> Script A
  | .block s => s
  | .child _ i => d.script i

inductive Layout (d : Program A) : Script A -> List (Piece A J) -> Prop where
  | block (s) : Layout d s [.block s]
  | child (j i) : Layout d (d.script i) [.child j i]
  | seq {s t : Script A} {xs ys : List (Piece A J)} : Layout d s xs -> Layout d t ys -> Layout d (.seq s t) (xs ++ ys)
  | left {s t : Script A} {xs : List (Piece A J)} : Layout d s xs -> Layout d (.alt s t) xs
  | right {s t : Script A} {ys : List (Piece A J)} : Layout d t ys -> Layout d (.alt s t) ys
  | stop {s : Script A} : Layout d (.loop s) []
  | more {s : Script A} {xs ys : List (Piece A J)} : Layout d s xs -> Layout d (.loop s) ys -> Layout d (.loop s) (xs ++ ys)

structure Route (d : Program A) (J : Type) (s : Script A) where
  pieces : List (Piece A J)
  valid : Layout d s pieces

namespace Route
variable {s t : Script A}
def block (s : Script A) : Route d J s := { pieces := _, valid := .block s }
def child (j : J) (i : Layer) : Route d J (d.script i) := { pieces := _, valid := .child j i }
def seq (p : Route d J s) (q : Route d J t) : Route d J (.seq s t) :=
  { pieces := _, valid := .seq p.valid q.valid }
def left (p : Route d J s) : Route d J (.alt s t) := { pieces := _, valid := .left p.valid }
def right (q : Route d J t) : Route d J (.alt s t) := { pieces := _, valid := .right q.valid }
def stop : Route d J (.loop s) := { pieces := _, valid := .stop }
def more (p : Route d J s) (q : Route d J (.loop s)) : Route d J (.loop s) :=
  { pieces := _, valid := .more p.valid q.valid }
end Route

abbrev Routes (d : Program A) (J : Type) (l : Layer) := List (Route d J (d.script l))

def layers (f : Layer -> Formula V) : Formula V :=
  .conj (f .drain) (.conj (f .reads) (.conj (f .input) (.conj (f .inputs) (f .session))))

def pre (i : Layer) (a k x : Code V) : Formula V := .rel (20 + i.ctorIdx) (pack a k x)
def post (i : Layer) (a k x : Code V) : Formula V := .rel (30 + i.ctorIdx) (pack a k x)
def path (d : Program A) (s : Script A) (x y : Code V) :=
  Flow.Uniform.run 11 (encode (bits (s.code d.label))) x y

local notation "up" => liftData
def shift (b : J -> Code V) : J -> Code (dataTy :: V) := fun i => up (b i)

def result (d : Program A) (l : Layer) (a k x : Code V) : Formula V :=
  .ex dataTy (.conj (post l (up a) (up k) v0) (path d (d.script l) (up x) v0))

def effect (d : Program A) (l : Layer) (a : Code V) : Formula V :=
  .all dataTy (.all dataTy (.imp (pre l (up (up a)) v1 v0) (result d l (up (up a)) v1 v0)))

def inv (d : Program A) (a : Code V) := layers (fun i => effect d i a)

def form (d : Program A) (l : Layer) :
    List (Piece A J) -> {V : List Ty} -> (J -> Code V) -> Code V -> Code V -> Code V -> Formula V
  | [], _, _, a, k, x => post l a k x
  | .block s :: ps, _, b, a, k, x =>
    .ex dataTy (.conj (expand 11 d.label s (up x) v0) (form d l ps (shift b) (up a) (up k) v0))
  | .child j i :: ps, _, b, a, k, x =>
    .ex dataTy (.conj (pre i (up (b j)) v0 (up x))
      (.all dataTy (.imp (post i (up (up (b j))) v1 v0)
        (form d l ps (shift (shift b)) (up (up a)) (up (up k)) v0))))

def choices (rs : Routes d J l) (b : J -> Code V) (a k x : Code V) : Formula V :=
  rs.foldr (fun p rest => .disj (form d l p.pieces b a k x) rest) .bot

def localCase (rs : (i : Layer) -> Routes d J i) (b : J -> Code V) (a : Code V) :=
  layers fun i => .all dataTy (.all dataTy (.imp (pre i (up (up a)) v1 v0)
    (choices (rs i) (shift (shift b)) (up (up a)) v1 v0)))

private theorem sub_path (s : Script A) (x y : Code V) (f : Subst V W) :
    (path d s x y).sub f = path d s (image f x) (image f y) := by
  change Flow.Uniform.run 11 (image f (encode (bits (s.code d.label)))) (image f x) (image f y) = _
  rw [Horn.image_encode]
  rfl

private theorem lift_up (f : Subst V W) (x : Code V) :
    image (lift dataTy f) (up x) = up (image f x) := by
  simp only [liftData, image_wk, image_lift]

private theorem inst_up (x y : Code V) : image (inst x) (up y) = y := by
  unfold liftData
  rw [image_comp]
  exact image_id _

private theorem sub_result (a k x : Code V) (f : Subst V W) :
    (result d l a k x).sub f = result d l (image f a) (image f k) (image f x) := by
  change Formula.ex dataTy (.conj (post l (image (lift dataTy f) (up a))
    (image (lift dataTy f) (up k)) v0) ((path d (d.script l) (up x) v0).sub (lift dataTy f))) = _
  rw [sub_path, lift_up, lift_up, lift_up]
  rfl

private theorem sub_effect (a : Code V) (f : Subst V W) :
    (effect d l a).sub f = effect d l (image f a) := by
  let g := lift dataTy (lift dataTy f)
  change Formula.all dataTy (.all dataTy (.imp (pre l (image g (up (up a))) v1 v0)
    ((result d l (up (up a)) v1 v0).sub g))) = _
  unfold g
  rw [sub_result, lift_up, lift_up]
  rfl

theorem sub_inv (a : Code V) (f : Subst V W) :
    (inv d a).sub f = inv d (image f a) := by
  simp only [inv, layers, Formula.sub, sub_effect]

variable {H : Context V} {a k x y z : Code V}

private theorem wrap (ok : Derives .free H (post l a k y))
    (h : Derives .free H (path d (d.script l) x y)) :
    Derives .free H (result d l a k x) := by
  refine .exI _ _ y ?_
  change Derives _ H (.conj (post l (image (inst y) (up a)) (image (inst y) (up k)) y)
    ((path d (d.script l) (up x) v0).sub (inst y)))
  rw [sub_path, inst_up, inst_up, inst_up]
  exact .pair _ _ ok h

private theorem select {f : Layer -> Formula V} (h : Derives .free H (layers f)) (i : Layer) :
    Derives .free H (f i) := by
  cases i
  . exact .first _ _ h
  . exact .first _ _ (.second _ _ h)
  . exact .first _ _ (.second _ _ (.second _ _ h))
  . exact .first _ _ (.second _ _ (.second _ _ (.second _ _ h)))
  . exact .second _ _ (.second _ _ (.second _ _ (.second _ _ h)))

private theorem applyEffect (p : Derives .free H (inv d a)) (h : Derives .free H (pre l a k x)) :
    Derives .free H (result d l a k x) := by
  have use := Derives.allE _ _ x (Derives.allE _ _ k (select p l))
  let f := lift dataTy (inst k)
  change Derives .free H (.imp (pre l (image (inst x) (image f (up (up a))))
    (image (inst x) (image f v1)) x) (((result d l (up (up a)) v1 v0).sub f).sub (inst x))) at use
  have same : image f v1 = up k := (image_wk dataTy k).symm
  rw [sub_result, sub_result, same, inst_up] at use
  unfold f at use
  rw [lift_up, inst_up, inst_up] at use
  exact .applyImp _ _ use h

private inductive Paths (d : Program A) (H : Context V) :
    List (Piece A J) -> Code V -> Code V -> Prop where
  | nil {x : Code V} : Paths d H [] x x
  | cons {p : Piece A J} {ps : List (Piece A J)} {x y z : Code V} : Derives .free H (path d (p.script d) x y) ->
      Paths d H ps y z -> Paths d H (p :: ps) x z

variable {ps qs : List (Piece A J)}

private theorem Paths.split (h : Paths d H (ps ++ qs) x z) :
    exists y, Paths d H ps x y /\ Paths d H qs y z := by
  induction ps generalizing x with
  | nil => exact .intro x (.intro .nil h)
  | cons p ps ih =>
    cases h with
    | cons h hs =>
      exact Exists.elim (ih hs) fun y q =>
        .intro y (.intro (.cons h q.1) q.2)

private theorem Paths.snoc {p : Piece A J} (h : Paths d H ps x y)
    (q : Derives .free H (path d (p.script d) y z)) : Paths d H (ps ++ [p]) x z := by
  induction h with
  | nil => exact .cons q .nil
  | cons h _ ih => exact .cons h (ih q)

private theorem Paths.under {B : Formula (dataTy :: V)} (h : Paths d H ps x y) :
    Paths d (B :: raise dataTy H) ps (up x) (up y) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    have w := h.sub (wk dataTy)
    rw [sub_path] at w
    exact .cons (weaken w) ih

private theorem assemble {s : Script A} (h : Layout d s ps) (p : Paths d H ps x y) :
    Derives .free H (path d s x y) := by
  induction h generalizing x y with
  | block | child =>
    cases p with
    | cons h hs => cases hs; exact h
  | @seq s t _ _ _ _ l r =>
    exact Exists.elim p.split fun m q =>
      Flow.Uniform.seq (s := encode (bits (s.code d.label))) (t := encode (bits (t.code d.label)))
      (y := m) (l q.1) (r q.2)
  | @left s t _ _ ih =>
    exact Flow.Uniform.takeLeft (s := encode (bits (s.code d.label)))
      (encode (bits (t.code d.label))) (ih p)
  | @right s t _ _ ih =>
    exact Flow.Uniform.takeRight (t := encode (bits (t.code d.label)))
      (encode (bits (s.code d.label))) (ih p)
  | @stop s => cases p; exact Flow.Uniform.stop (s := encode (bits (s.code d.label)))
  | @more s _ _ _ _ l r =>
    exact Exists.elim p.split fun m q =>
      Flow.Uniform.more (s := encode (bits (s.code d.label))) (y := m) (l q.1) (r q.2)

private theorem under {B : Formula (dataTy :: V)} (h : Derives .free H (inv d a)) :
    Derives .free (B :: raise dataTy H) (inv d (up a)) := by
  have w := h.sub (wk dataTy)
  rw [sub_inv] at w
  exact weaken w

private theorem execute {b : J -> Code V} (layout : Layout d (d.script l) (qs ++ ps))
    (past : Paths d H qs z x) (child : forall j, Derives .free H (inv d (b j)))
    (h : Derives .free H (form d l ps b a k x)) : Derives .free H (result d l a k z) := by
  induction ps generalizing V qs with
  | nil =>
    rw [List.append_nil] at layout
    exact wrap h (assemble layout past)
  | cons p ps ih =>
    cases p with
    | block s =>
      rw [form] at h
      refine .exE _ _ _ h ?_
      unfold Formula.up
      rw [sub_result]
      refine ih (qs := qs ++ [.block s]) (x := v0) (b := shift b)
        (by rw [List.append_assoc]; exact layout) (past.under.snoc ?_) (fun j => under (child j))
        (.second _ _ (.hyp _ (.head _)))
      exact expanded (s := s) (label := d.label) (.first _ _ (.hyp _ (.head _)))
    | child j i =>
      rw [form] at h
      refine .exE _ _ _ h ?_
      unfold Formula.up
      rw [sub_result]
      let C := Formula.conj (pre i (up (b j)) v0 (up x))
        (.all dataTy (.imp (post i (up (up (b j))) v1 v0)
          (form d l ps (shift (shift b)) (up (up a)) (up (up k)) v0)))
      have hit : Derives .free (C :: raise dataTy H) C := .hyp _ (.head _)
      have sub := applyEffect (l := i) (k := v0) (x := up x) (under (child j)) (.first _ _ hit)
      refine .exE _ _ _ sub ?_
      unfold Formula.up
      rw [sub_result]
      refine ih (qs := qs ++ [.child j i]) (x := v0) (b := shift (shift b))
        (by rw [List.append_assoc]; exact layout)
        ((past.under.under).snoc (.second _ _ (.hyp _ (.head _))))
        (fun t => under (under (child t))) ?_
      exact .applyImp _ _ (weaken (openRaised (.second _ _ hit))) (.first _ _ (.hyp _ (.head _)))

private theorem choose {b : J -> Code V} {rs : Routes d J l}
    (child : forall j, Derives .free H (inv d (b j)))
    (h : Derives .free H (choices rs b a k x)) : Derives .free H (result d l a k x) := by
  induction rs generalizing H with
  | nil => exact .absurd _ h
  | cons p rs ih =>
    unfold choices at h
    rw [List.foldr_cons] at h
    refine .casesOnSum _ _ _ h ?_ (ih (fun j => weaken (child j)) (.hyp _ (.head _)))
    exact execute (ps := p.pieces) (qs := []) p.valid .nil (fun j => weaken (child j)) (.hyp _ (.head _))

theorem derive {b : J -> Code V} {rs : (i : Layer) -> Routes d J i}
    (child : forall j, Derives .free H (inv d (b j)))
    (h : Derives .free H (localCase rs b a)) : Derives .free H (inv d a) := by
  have part (i : Layer) : Derives .free H (effect d i a) := by
    apply Derives.allI
    apply Derives.allI
    apply Derives.introImp
    have w := openRaised (openRaised (select h i))
    refine choose (rs := rs i) (b := shift (shift b)) (fun j => ?_)
      (.applyImp _ _ (weaken w) (.hyp _ (.head _)))
    have q := ((child j).sub (wk dataTy)).sub (wk dataTy)
    rw [sub_inv, sub_inv] at q
    exact weaken q
  exact .pair _ _ (part _) (.pair _ _ (part _) (.pair _ _ (part _) (.pair _ _ (part _) (part _))))

end Gnosis.Verifier.Stream.Copy.ControlPlan
