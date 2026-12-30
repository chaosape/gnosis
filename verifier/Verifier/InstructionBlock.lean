import Verifier.UniformAgreement

/-! Expand a loop-free script into an R formula over individual rows.
Only sequence introduces an intermediate point. Nested loops require
an induction argument and cannot be discharged by this expansion. -/
namespace Gnosis.Verifier.Flow.Uniform
open Gnosis.Libraries Gnosis.Libraries.Control
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Horn (dataTy Code encode read)
open Subst
open ApiEmbedding (bits)

variable {A X : Type} {V W : List Ty} {n : Nat} {H : Context V} {x y : Code V}

def liftData (x : Code V) := image (wk dataTy) x

def expand (n : Nat) (label : A -> Object.Data) :
    Script A -> {V : List Ty} -> Code V -> Code V -> Formula V
  | .atom i, _, x, y => .rel n (row (encode (bits (label i))) x y)
  | .seq s t, _, x, y => .ex dataTy (.conj (expand n label s (liftData x) v0)
      (expand n label t v0 (liftData y)))
  | .alt s t, _, x, y => .disj (expand n label s x y) (expand n label t x y)
  | .loop _, _, _, _ => .bot

def Straight : Script A -> Prop
  | .atom _ => True
  | .seq s t | .alt s t => Straight s /\ Straight t
  | .loop _ => False

variable {label : A -> Object.Data} {s : Script A}

private theorem liftData_image (f : Subst V W) (x : Code V) :
    image (lift dataTy f) (liftData x) = liftData (image f x) := by
  simp only [liftData, image_wk, image_lift]

theorem expand_sub (s : Script A) (f : Subst V W) :
    (expand n label s x y).sub f = expand n label s (image f x) (image f y) := by
  induction s generalizing V W with
  | atom i =>
    change Formula.rel n (row (image f (encode (bits (label i)))) (image f x) (image f y)) = _
    rw [Horn.image_encode]
    rfl
  | seq l r a b =>
    simp only [expand, Formula.sub, a, b, liftData_image]
    rfl
  | alt l r a b => simp only [expand, Formula.sub, a, b]
  | loop => rfl

theorem expanded (h : Derives .free H (expand n label s x y)) :
    Derives .free H (run n (encode (bits (s.code label))) x y) := by
  induction s generalizing V with
  | atom i => exact atom (i := encode (bits (label i))) h
  | seq l r a b =>
    refine .exE _ _ _ h ?_
    change Derives _ _ (run n (image (wk dataTy) (encode (bits ((Script.seq l r).code label))))
      (liftData x) (liftData y))
    rw [Horn.image_encode]
    exact seq (s := encode (bits (l.code label))) (t := encode (bits (r.code label))) (y := v0)
      (a (.first _ _ (.hyp _ (.head _)))) (b (.second _ _ (.hyp _ (.head _))))
  | alt l r a b =>
    refine .casesOnSum _ _ _ h ?_ ?_
    . exact takeLeft (encode (bits (r.code label))) (a (.hyp _ (.head _)))
    . exact takeRight (encode (bits (l.code label))) (b (.hyp _ (.head _)))
  | loop => exact .absurd _ h

theorem expandAt {step : A -> X -> X -> Prop} {state : X -> Object.Data}
    {f : LocalEvidence.Facts} {e : Subst V []} {u v : X}
    (ok : forall d, Row step label state d -> f n d)
    (fixed : Straight s) (p : Run step s u v)
    (hx : read (image e x) = bits (state u)) (hy : read (image e y) = bits (state v)) :
    Forces (LocalEvidence.model f) () e (expand n label s x y) := by
  induction s generalizing V u v with
  | loop => cases fixed
  | atom i =>
    change f n (.pair .tip (.pair (read (image e (encode (bits (label i)))))
      (.pair (read (image e x)) (read (image e y)))))
    rw [Horn.image_encode, Horn.read_encode, hx, hy]
    exact ok _ (.intro i (.intro u (.intro v (.intro (Flow.atom.mp p) rfl))))
  | alt l r a b =>
    rcases Flow.alt.mp p with left | right
    . exact .inl (a fixed.1 left hx hy)
    . exact .inr (b fixed.2 right hx hy)
  | seq l r a b =>
    let .intro m (.intro left right) := Flow.seq.mp p
    let t : Code [] := encode (bits (state m))
    refine .intro t (.intro (a fixed.1 left ?_ (Horn.read_encode _))
      (b fixed.2 right (Horn.read_encode _) ?_))
    . rwa [liftData, image_comp, push_wk]
    . rwa [liftData, image_comp, push_wk]

end Gnosis.Verifier.Flow.Uniform
