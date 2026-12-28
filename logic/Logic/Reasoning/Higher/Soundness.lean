import Logic.Reasoning.Higher.Derivation
import Logic.Reasoning.Higher.Principles

/-! Soundness for every parameter scope, preorder and persistent
interpretation. In the generic rules take a common cofinite set for
the entire observation list and, on elimination, the generic premise. -/

namespace Logic.Reasoning.Higher

open BinderTrial
variable {V W U K : List Ty} {s a b : Ty}

open Subst

variable {M : Model K} {w v : World M} {H : Context V} {A : Formula V}
  {e : Subst V K} {mode : RMode}

def Satisfies (M : Model K) (w : World M) (e : Subst V K) (H : Context V) :=
  forall A, List.Mem A H -> Forces M w e A

namespace Satisfies

theorem future (h : Satisfies M w e H) (le : M.frame.le w v) :
    Satisfies M v e H := fun _ m => Forces.future le (h _ m)

theorem cons (h : Satisfies M w e H) (p : Forces M w e A) :
    Satisfies M w e (A :: H) := by
  intro _ m
  cases m with
  | head => exact p
  | tail _ k => exact h _ k

theorem raised (h : Satisfies M w e H) (x : Tm K s) :
    Satisfies M w (push x e) (raise s H) := by
  intro _ m
  cases List.mem_map.mp m
  rename_i t ht
  rw [<- ht.2, Forces.up]
  exact h _ ht.1

theorem observations (h : Satisfies M w e H) (L : List (Watch V)) :
    BinderTrial.Generic (fun n => Satisfies M w (push (.atom n) e) (assumeFresh L H)) := by
  induction L with
  | nil => exact Exists.intro [] (fun n _ => h.raised (.atom n))
  | cons item L ih =>
    cases item with
    | term t =>
      cases ih; rename_i avoid old
      exact Exists.intro (avoid ++ (image e t).support) (by
        intro n hn
        apply (old n (fun k => hn (List.mem_append_left _ k))).cons
        change Apart _ (Quotient.mk _ (image (push (.atom n) e) (image (wk .name) t)))
        rw [image_comp, push_wk]
        exact Exists.intro n (Exists.intro (image e t) (And.intro rfl
          (And.intro rfl (fun k => hn (List.mem_append_right _ k))))))

end Satisfies

theorem Derives.soundness (proof : Derives mode H A)
    (M : Model K) (w : World M) (e : Subst V K) (h : Satisfies M w e H) :
    Forces M w e A := by
  induction proof generalizing w with
  | hyp A member => exact h A member
  | absurd _ _ ih => exact False.elim (ih w e h)
  | pair _ _ _ _ ih jh => exact And.intro (ih w e h) (jh w e h)
  | first _ _ _ ih => exact (ih w e h).1
  | second _ _ _ ih => exact (ih w e h).2
  | inl _ _ _ ih => exact Or.inl (ih w e h)
  | inr _ _ _ ih => exact Or.inr (ih w e h)
  | casesOnSum _ _ _ _ _ _ ih jh kh =>
      exact (ih w e h).elim (fun l => jh w e (h.cons l)) (fun r => kh w e (h.cons r))
  | introImp _ _ _ ih => exact fun u le p => ih u e ((h.future le).cons p)
  | applyImp _ _ _ _ ih jh => exact ih w e h w (M.frame.refl w) (jh w e h)
  | allI _ _ _ ih => exact fun u le x => ih u _ ((h.future le).raised x)
  | allE s D x _ ih =>
      rw [Forces.openAt]
      exact ih w e h w (M.frame.refl w) _
  | exI s D x _ ih =>
      have hx := ih w e h
      rw [Forces.openAt] at hx
      exact Exists.intro _ hx
  | exE s D C _ _ ih jh =>
      cases ih w e h; rename_i x hx
      have result := jh w _ ((h.raised x).cons hx)
      rw [Forces.up] at result
      exact result
  | genericI L N _ ih => exact Generic.map (h.observations L) (fun n hn => ih w _ hn)
  | genericE L N C _ _ ih jh =>
      have both := BinderTrial.Generic.shared.mpr
        (And.intro (h.observations L) (show BinderTrial.Generic _ from ih w e h))
      cases both.pick []; rename_i n hn
      have result := jh w _ (hn.2.1.cons hn.2.2)
      rw [Forces.up] at result
      exact result
  | same => rfl
  | replace s x y D _ _ ih jh =>
      have eq := (value_eq e x y).mp (ih w e h)
      have original := jh w e h
      rw [Forces.openAt] at original
      rw [Forces.openAt, <- Forces.congruent w D (Same.push (f := e) (fun _ _ => .refl _) eq)]
      exact original
  | beta s a t x => exact (value_eq _ _ _).mpr ((Conv.beta t x).act _)
  | eta s a f => exact (value_eq _ _ _).mpr ((Conv.eta f).act _)
  | distinct n m ne =>
      refine Exists.intro n (Exists.intro (.atom m) (And.intro rfl (And.intro rfl ?_)))
      intro k
      cases k with
      | head => exact ne rfl
      | tail _ j => cases j
  | clash u v _ _ ih jh =>
      have ap : Apart (value e u) (value e v) := ih w e h
      have eq : value e u = value e v := jh w e h
      rw [eq] at ap
      exact apart_irrefl _ ap
  | principle r =>
      rw [Forces.closed]
      exact r.valid M w
  | cut _ _ _ _ _ ih jh => exact jh w e (h.cons (ih w e h))

def trivialModel : Model [] where
  frame :=
    { World := Unit
      le := fun _ _ => True
      refl := fun _ => True.intro
      trans := fun _ h => h }
  test := fun _ _ _ => False
  future := by intros; contradiction

theorem Derives.consistent (mode : RMode) :
    Not (Derives mode (V := []) [] .bot) := by
  intro proof
  exact proof.soundness trivialModel () empty (by intro _ m; cases m)

end Logic.Reasoning.Higher
