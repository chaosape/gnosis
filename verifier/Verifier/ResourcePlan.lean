import Verifier.UniformPath
import Verifier.SessionLogic

/-! A finite plan for a *single* protocol constructor. A tick spends
one authorized row. A child requires its precondition and must work
for every state satisfying its postcondition. Thus a client cannot
guess a convenient final heap. The plan has no recursion on sessions. -/
namespace Gnosis.Verifier.Stream.Copy.ResourcePlan
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Subst
open Horn (Code dataTy)
open Horn.Algebra (pair)
open Flow.Uniform (v0 v1 v2 v3 pack row single loop run weaken openRaised)

variable {J : Type} {V W : List Ty}

inductive Plan (J : Type) where
  | finish
  | tick (rest : Plan J)
  | child (j : J) (rest : Plan J)
  | alt (p q : Plan J)

def up (x : Code V) := image (wk dataTy) x
def shift (b : J -> Code V) : J -> Code (dataTy :: V) := fun i => up (b i)

def pre (a x : Code V) : Formula V := .rel 13 (pair a x)
def post (a x y : Code V) : Formula V := .rel 14 (pack a x y)
def action (x y : Code V) : Formula V := .rel 12 (row Horn.emptyTree x y)
def travel (x y : Code V) := run 12 (loop (single Horn.emptyTree)) x y

def Plan.form : Plan J -> {V : List Ty} -> (J -> Code V) -> Code V -> Code V -> Code V -> Formula V
  | .finish, _, _, a, x, y => post a x y
  | .tick rest, _, b, a, x, y =>
    .ex dataTy (.conj (action (up y) v0) (rest.form (shift b) (up a) (up x) v0))
  | .child j rest, _, b, a, x, y =>
    .conj (pre (b j) y) (.all dataTy (.imp (post (up (b j)) (up y) v0)
      (rest.form (shift b) (up a) (up x) v0)))
  | .alt p q, _, b, a, x, y => .disj (p.form b a x y) (q.form b a x y)

def cont (a x z : Code V) : Formula V :=
  .all dataTy (.imp (post (up a) (up x) v0) (travel v0 (up z)))

def effect (a : Code V) : Formula V :=
  .all dataTy (.all dataTy (.imp (.conj (pre (up (up a)) v1) (cont (up (up a)) v1 v0))
    (travel v1 v0)))

def planAt (p : Plan J) (b : J -> Code V) (a : Code V) : Formula V :=
  .all dataTy (.imp (pre (up a) v0) (p.form (shift b) (up a) v0 v0))

private theorem lift_up (f : Subst V W) (x : Code V) :
    image (lift dataTy f) (up x) = up (image f x) := by
  simp only [up, image_wk, image_lift]

private theorem inst_up (x y : Code V) : image (inst x) (up y) = y := by
  unfold up
  rw [image_comp]
  exact image_id _

private theorem sub_cont (f : Subst V W) (a x z : Code V) :
    (cont a x z).sub f = cont (image f a) (image f x) (image f z) := by
  change Formula.all dataTy (.imp (post (image (lift dataTy f) (up a))
    (image (lift dataTy f) (up x)) v0) (travel v0 (image (lift dataTy f) (up z)))) = _
  rw [lift_up, lift_up, lift_up]
  rfl

private theorem sub_effect (f : Subst V W) (a : Code V) :
    (effect a).sub f = effect (image f a) := by
  let g := lift dataTy (lift dataTy f)
  change Formula.all dataTy (.all dataTy (.imp (.conj (pre (image g (up (up a))) v1)
    ((cont (up (up a)) v1 v0).sub g)) (travel v1 v0))) = _
  unfold g
  rw [sub_cont, lift_up, lift_up]
  rfl

private theorem Plan.sub (p : Plan J) (b : J -> Code V) (a x y : Code V) (f : Subst V W) :
    (p.form b a x y).sub f =
      p.form (fun i => image f (b i)) (image f a) (image f x) (image f y) := by
  induction p generalizing V W with
  | finish => rfl
  | alt _ _ l r => simp only [form, Formula.sub, l, r]
  | tick p ih =>
    change Formula.ex dataTy (.conj (action (image (lift dataTy f) (up y)) v0)
      ((p.form (shift b) (up a) (up x) v0).sub (lift dataTy f))) = _
    rw [ih]
    simp only [shift, lift_up]
    rfl
  | child j p ih =>
    change Formula.conj (pre (image f (b j)) (image f y))
      (.all dataTy (.imp (post (image (lift dataTy f) (up (b j))) (image (lift dataTy f) (up y)) v0)
        ((p.form (shift b) (up a) (up x) v0).sub (lift dataTy f)))) = _
    rw [ih]
    simp only [shift, lift_up]
    rfl

variable {H : Context V} {a x y z : Code V}

private theorem applyCont (k : Derives .free H (cont a x z))
    (h : Derives .free H (post a x y)) : Derives .free H (travel y z) := by
  have use := Derives.allE _ _ y k
  change Derives .free H (.imp (post (image (inst y) (up a)) (image (inst y) (up x)) y)
    (travel y (image (inst y) (up z)))) at use
  rw [inst_up, inst_up, inst_up] at use
  exact .applyImp _ _ use h

theorem applyEffect (p : Derives .free H (effect a)) (h : Derives .free H (pre a x))
    (k : Derives .free H (cont a x z)) : Derives .free H (travel x z) := by
  have use := Derives.allE _ _ z (Derives.allE _ _ x p)
  let f := lift dataTy (inst x)
  change Derives .free H (.imp
    (.conj (pre (image (inst z) (image f (up (up a)))) (image (inst z) (image f v1)))
      (((cont (up (up a)) v1 v0).sub f).sub (inst z))) (travel (image (inst z) (image f v1)) z)) at use
  have same : image f v1 = up x := (image_wk dataTy x).symm
  rw [sub_cont, sub_cont, same, inst_up] at use
  unfold f at use
  rw [lift_up, inst_up, inst_up] at use
  exact .applyImp _ _ use (.pair _ _ h k)

private theorem under {B : Formula V} {D : Formula (dataTy :: V)}
    (h : Derives .free H B) : Derives .free (D :: raise dataTy H) (B.up dataTy) :=
  Inclusion.transport (h.sub (wk dataTy)) (fun m => .tail _ m)

private theorem execute (p : Plan J) (b : J -> Code V)
    (children : forall i, Derives .free H (effect (b i)))
    (k : Derives .free H (cont a x z)) (d : Derives .free H (p.form b a x y)) :
    Derives .free H (travel y z) := by
  induction p generalizing V with
  | finish => exact applyCont k d
  | alt l r left right =>
    exact .casesOnSum _ _ _ d
      (left b (fun i => weaken (children i)) (weaken k) (.hyp _ (.head _)))
      (right b (fun i => weaken (children i)) (weaken k) (.hyp _ (.head _)))
  | tick p ih =>
    apply Derives.exE _ _ _ d
    refine Flow.Uniform.more (s := single Horn.emptyTree) (x := up y) (y := v0) (z := up z)
      (Flow.Uniform.atom (.first _ _ (.hyp _ (.head _)))) ?_
    apply ih (a := up a) (x := up x) (shift b) _ _ (.second _ _ (.hyp _ (.head _)))
    . intro i
      unfold shift up
      rw [<- sub_effect]
      exact under (children i)
    . unfold up
      rw [<- sub_cont]
      exact under k
  | child j p ih =>
    refine applyEffect (children j) (.first _ _ d) ?_
    apply Derives.allI
    apply Derives.introImp
    apply ih (a := up a) (x := up x) (shift b)
    . intro i
      unfold shift up
      rw [<- sub_effect]
      exact under (children i)
    . unfold up
      rw [<- sub_cont]
      exact under k
    . have f := Derives.second _ _ d
      apply Derives.applyImp (post (up (b j)) (up y) v0) _ _ (.hyp _ (.head _))
      exact weaken (openRaised f)

theorem discharge (p : Plan J) (b : J -> Code V)
    (children : forall i, Derives .free H (effect (b i)))
    (d : Derives .free H (planAt p b a)) : Derives .free H (effect a) := by
  apply Derives.allI
  apply Derives.allI
  apply Derives.introImp
  refine execute (a := up (up a)) (x := v1) p (shift (shift b)) ?_
    (.second _ _ (.hyp _ (.head _))) ?_
  . intro i
    unfold shift up
    rw [<- sub_effect, <- sub_effect]
    exact under ((children i).sub (wk dataTy))
  . have raised := (openRaised d).sub (wk dataTy)
    change Derives _ _ (.imp (pre (up (up a)) v1)
      ((p.form (shift b) (up a) v0 v0).sub (wk dataTy))) at raised
    rw [Plan.sub] at raised
    exact .applyImp _ _ (Inclusion.transport raised (fun m => .tail _ m))
      (.first _ _ (.hyp _ (.head _)))

end Gnosis.Verifier.Stream.Copy.ResourcePlan
