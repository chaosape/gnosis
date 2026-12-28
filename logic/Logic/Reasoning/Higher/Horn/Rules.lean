import Logic.Reasoning.Higher.Horn
import Logic.Reasoning.Higher.Mutual

/-! Every finite rule instance produces an R proof by folding, choosing
the branch and witnesses, and supplying proofs for all recursive calls. -/

namespace Logic.Reasoning.Higher.Horn

open BinderTrial Subst
variable {V W : List Ty} {n : Nat}

variable {X Y : Type} [Algebra X] [Algebra Y]

theorem Clause.restrict (c : Clause n) (P : Y -> Prop) (e : Fin n -> X) (f : X -> Y)
    (nil : f Algebra.tip = Algebra.tip)
    (fork : forall x y, f (Algebra.pair x y) = Algebra.pair (f x) (f y))
    (h : c.closed P (fun i => f (e i))) :
    c.closed (fun x => P (f x)) e := by
  induction c with
  | head t => rw [closed] at *; rw [t.map e f nil fork]; exact h
  | need t _ ih =>
    rw [closed] at *
    intro ht
    rw [t.map e f nil fork] at ht
    exact ih e (h ht)
  | alt _ _ ih jh => exact And.intro (ih e h.1) (jh e h.2)
  | bind _ ih =>
    intro x
    apply ih
    have eq : (fun i => f (extend x e i)) = extend (f x) (fun i => f (e i)) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [eq]
    exact h (f x)

variable {m : RMode} {H : Context W}

def result (d : Program) (c : Clause n) (e : Fin n -> Code V) (x : Code V) :=
  (c.compile e x).fill (point .least (block d))

private theorem introduce (d : Program) (c : Clause n) (e : Fin n -> Code V)
    (x : Code V) (f : Code W -> Subst V W)
    (args : Fin n -> Code W)
    (fixed : forall t i, image (f t) (e i) = args i)
    (target : forall t, image (f t) x = t)
    (finish : forall t, Derives m H ((result d c e x).sub (f t)) ->
      Derives m H (query d t)) :
    c.closed (fun t => Derives m H (query d t)) args := by
  induction c generalizing V with
  | head u =>
    apply finish (u.eval args)
    simp only [result, Clause.compile, Body.fill, Formula.sub, map_pattern, funext (fixed _), target]
    exact .same _ _
  | need u c ih =>
    intro h
    apply ih e x f args fixed target
    intro t proof
    apply finish
    refine .pair _ _ ?_ proof
    change Derives m H (query d (image (f t) (u.eval e)))
    rw [map_pattern, funext (fixed t)]
    exact h
  | alt l r ih jh =>
    constructor
    next =>
      apply ih e x f args fixed target
      intro t proof
      apply finish
      exact .inl _ _ proof
    next =>
      apply jh e x f args fixed target
      intro t proof
      apply finish
      exact .inr _ _ proof
  | bind c ih =>
    intro a
    apply ih (raiseArgs e) (image (wk dataTy) x) (fun t => push a (f t)) (extend a args)
    next =>
      intro t
      exact congrFun ((map_raise e (f t) a).trans (by rw [funext (fixed t)]))
    next => intro t; rw [image_comp, push_wk, target]
    next =>
      intro t proof
      apply finish
      refine .exI _ _ a ?_
      change Derives m H (Formula.openAt a
        ((result d c (raiseArgs e) (image (wk dataTy) x)).sub (lift dataTy (f t))))
      unfold Formula.openAt
      rw [Formula.sub_comp]
      have eq : Assignment.comp (inst a) (lift dataTy (f t)) = push a (f t) := by
        rw [show inst a = push a (Assignment.identity W) by
          funext s i; cases i <;> rfl, push_lift]
        congr 1
        funext s i
        exact image_id _
      rw [eq]
      exact proof

theorem rules (d : Program) (m : RMode) (H : Context V) :
    Closed d (fun t => Derives m H (query d t)) := by
  apply introduce d d (V := [dataTy]) Fin.elim0 (.var (.head dataTy))
    (fun t => push t empty) Fin.elim0
  next => intro _ i; exact Fin.elim0 i
  next => intro _; rfl
  next => intro t h; exact .fold .least (block d) selfSlot t h

theorem groundRules (d : Program) (m : RMode) (H : Context V) :
    Closed d (fun x => Derives m H (query d (encode x))) := by
  apply Clause.restrict d (fun t => Derives m H (query d t)) Fin.elim0 encode rfl
    (fun _ _ => rfl)
  have eq : (fun i : Fin 0 => encode (V := V) (Fin.elim0 i)) = Fin.elim0 :=
    funext (fun i => nomatch i)
  rw [eq]
  exact rules d m H

end Logic.Reasoning.Higher.Horn
