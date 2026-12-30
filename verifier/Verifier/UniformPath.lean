import Logic.Reasoning.Higher.Horn
import Logic.Reasoning.Higher.Mutual
import Logic.Reasoning.Higher.Cut

/-! Reachability in R. Only the single instruction alternative consults
a relation symbol. Every other alternative connects subgoals directly
at the same state term. Variables can stand for scripts or states. -/
namespace Gnosis.Verifier.Flow.Uniform
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Subst
open Horn (dataTy Code encode selfSlot)
open Horn.Algebra (pair)

variable {V W : List Ty}

abbrev v0 : Code (dataTy :: V) :=
  .var (.head _)
abbrev v1 : Code (dataTy :: dataTy :: V) :=
  .var (.tail _ (.head _))
abbrev v2 : Code (dataTy :: dataTy :: dataTy :: V) :=
  .var (.tail _ (.tail _ (.head _)))
abbrev v3 : Code (dataTy :: dataTy :: dataTy :: dataTy :: V) :=
  .var (.tail _ (.tail _ (.tail _ (.head _))))
abbrev v4 : Code (dataTy :: dataTy :: dataTy :: dataTy :: dataTy :: V) :=
  .var (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
abbrev v5 : Code (dataTy :: dataTy :: dataTy :: dataTy :: dataTy :: dataTy :: V) :=
  .var (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def number : Nat -> Bits
  | 0 => .tip
  | n+1 => .pair .tip (number n)

def tag (n : Nat) (x : Code V) := pair (encode (number n)) x
def pack (s x y : Code V) := pair s (pair x y)
def row (i x y : Code V) := tag 0 (pack i x y)
def single (i : Code V) := tag 0 i
def chain (s t : Code V) := tag 1 (pair s t)
def choice (s t : Code V) := tag 2 (pair s t)
def loop (s : Code V) := tag 3 s

abbrev Rule (V : List Ty) := Body [dataTy] V

def equation (n : Nat) : Rule [dataTy] :=
  let leaf : Rule [dataTy] := .ex dataTy (.ex dataTy (.ex dataTy
    (.both (.eq v3 (pack (single v2) v1 v0)) (.test n (row v2 v1 v0)))))
  let seq : Rule [dataTy] := .ex dataTy (.ex dataTy (.ex dataTy (.ex dataTy (.ex dataTy
    (.both (.eq v5 (pack (chain v4 v3) v2 v0))
      (.both (.call selfSlot (pack v4 v2 v1)) (.call selfSlot (pack v3 v1 v0))))))))
  let branch (s : Code [dataTy,dataTy,dataTy,dataTy,dataTy]) : Rule [dataTy] :=
    .ex dataTy (.ex dataTy (.ex dataTy (.ex dataTy
      (.both (.eq v4 (pack (choice v3 v2) v1 v0)) (.call selfSlot (pack s v1 v0))))))
  let stop : Rule [dataTy] := .ex dataTy (.ex dataTy (.eq v2 (pack (loop v1) v0 v0)))
  let more : Rule [dataTy] := .ex dataTy (.ex dataTy (.ex dataTy (.ex dataTy
    (.both (.eq v4 (pack (loop v3) v2 v0))
      (.both (.call selfSlot (pack v3 v2 v1)) (.call selfSlot (pack (loop v3) v1 v0)))))))
  .either leaf (.either seq (.either (branch v3) (.either (branch v2) (.either stop more))))

def block (n : Nat) : Block [dataTy] := .cons (equation n) .nil

def run (n : Nat) (s x y : Code V) : Formula V :=
  .fix .least (block n) selfSlot (pack s x y)

variable {n : Nat} {H : Context W}

private def filled (n : Nat) (b : Rule V) (f : Subst V W) :=
  (b.fill (point .least (block n))).sub f

private theorem witness (b : Rule (dataTy :: V)) (f : Subst V W) (t : Code W)
    (h : Derives .free H (filled n b (push t f))) :
    Derives .free H (filled n (.ex dataTy b) f) := by
  refine .exI _ _ t ?_
  change Derives .free H (Formula.openAt t ((b.fill (point .least (block n))).sub (lift dataTy f)))
  unfold Formula.openAt
  rw [Formula.sub_comp]
  have eq : Assignment.comp (inst t) (lift dataTy f) = push t f := by
    rw [show inst t = push t (Assignment.identity W) by funext s i; cases i <;> rfl, push_lift]
    congr 1
    funext s i
    exact image_id _
  rwa [eq]

private theorem fold {s x y : Code W}
    (h : Derives .free H (filled n (equation n) (push (pack s x y) empty))) :
    Derives .free H (run n s x y) := .fold _ _ _ _ h

private theorem left {b c : Rule V} {f : Subst V W}
    (h : Derives .free H (filled n b f)) : Derives .free H (filled n (.either b c) f) :=
  .inl _ _ h

private theorem right {b c : Rule V} {f : Subst V W}
    (h : Derives .free H (filled n c f)) : Derives .free H (filled n (.either b c) f) :=
  .inr _ _ h

variable {i s t x y z : Code W}

theorem atom (h : Derives .free H (.rel n (row i x y))) :
    Derives .free H (run n (single i) x y) := by
  apply fold
  unfold equation
  apply left
  apply witness _ _ i
  apply witness _ _ x
  apply witness _ _ y
  exact .pair _ _ (.same _ _) h

theorem seq (h : Derives .free H (run n s x y)) (k : Derives .free H (run n t y z)) :
    Derives .free H (run n (chain s t) x z) := by
  apply fold
  unfold equation
  apply right
  apply left
  apply witness _ _ s
  apply witness _ _ t
  apply witness _ _ x
  apply witness _ _ y
  apply witness _ _ z
  exact .pair _ _ (.same _ _) (.pair _ _ h k)

theorem takeLeft (t : Code W) (h : Derives .free H (run n s x y)) :
    Derives .free H (run n (choice s t) x y) := by
  apply fold
  unfold equation
  apply right
  apply right
  apply left
  apply witness _ _ s
  apply witness _ _ t
  apply witness _ _ x
  apply witness _ _ y
  exact .pair _ _ (.same _ _) h

theorem takeRight (s : Code W) (h : Derives .free H (run n t x y)) :
    Derives .free H (run n (choice s t) x y) := by
  apply fold
  unfold equation
  apply right
  apply right
  apply right
  apply left
  apply witness _ _ s
  apply witness _ _ t
  apply witness _ _ x
  apply witness _ _ y
  exact .pair _ _ (.same _ _) h

theorem stop : Derives .free H (run n (loop s) x x) := by
  apply fold
  unfold equation
  iterate 4 apply right
  apply left
  apply witness _ _ s
  apply witness _ _ x
  exact .same _ _

theorem more (h : Derives .free H (run n s x y)) (k : Derives .free H (run n (loop s) y z)) :
    Derives .free H (run n (loop s) x z) := by
  apply fold
  unfold equation
  iterate 5 apply right
  apply witness _ _ s
  apply witness _ _ x
  apply witness _ _ y
  apply witness _ _ z
  exact .pair _ _ (.same _ _) (.pair _ _ h k)

/-- The three composition laws quantify over all labels, scripts and
states in R. No table of allowed intermediate states occurs in them. -/
def laws (n : Nat) : Formula [] :=
  .conj (.all dataTy (.all dataTy (.all dataTy
    (.imp (.rel n (row v2 v1 v0)) (run n (single v2) v1 v0)))))
  (.conj (.all dataTy (.all dataTy (.all dataTy (.all dataTy (.all dataTy
    (.imp (.conj (run n v4 v2 v1) (run n v3 v1 v0)) (run n (chain v4 v3) v2 v0)))))))
    (.all dataTy (.all dataTy (.all dataTy (.all dataTy
      (.imp (.conj (run n v3 v2 v1) (run n (loop v3) v1 v0)) (run n (loop v3) v2 v0)))))))

theorem composition (n : Nat) : Derives .free [] (laws n) := by
  refine .pair _ _ ?_ (.pair _ _ ?_ ?_)
  . iterate 3 apply Derives.allI
    exact .introImp _ _ (atom (.hyp _ (.head _)))
  . iterate 5 apply Derives.allI
    apply Derives.introImp
    exact seq (y := v1) (.first _ _ (.hyp _ (.head _))) (.second _ _ (.hyp _ (.head _)))
  . iterate 4 apply Derives.allI
    apply Derives.introImp
    exact more (y := v1) (.first _ _ (.hyp _ (.head _))) (.second _ _ (.hyp _ (.head _)))

theorem weaken {H : Context V} {B C : Formula V} (h : Derives .free H B) :
    Derives .free (C :: H) B := Inclusion.transport h (fun m => .tail _ m)

/-- Move under a binder, then instantiate the universal at that
binder. There is no restriction on the terms in the outer context. -/
theorem openRaised {H : Context V} {B : Formula (dataTy :: V)} (h : Derives .free H (.all dataTy B)) :
    Derives .free (raise dataTy H) B := by
  have use := Derives.allE _ _ v0 (h.sub (wk dataTy))
  unfold Formula.openAt at use
  rw [Formula.sub_comp] at use
  have same : Assignment.comp (inst (v0 (V := V))) (lift dataTy (wk dataTy)) =
      Assignment.identity (dataTy :: V) := by
    funext s i
    cases i <;> rfl
  rwa [same, Formula.sub_id] at use

end Gnosis.Verifier.Flow.Uniform
