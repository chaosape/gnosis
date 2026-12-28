import Logic.Reasoning.Specification.Propositional.Internal.Steps

/-! Algebra of the open proof steps. No interpretation, SL judgments or
SL lemmas are imported. The induction hypothesis must work at every
height and for every pending permutation, including the final one. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

variable {X : Type} [Algebra X] {P : X -> Prop}

def Merge (P : X -> Prop) (d : X) :=
  forall m n h c x k, P (budget m n h c) ->
    P (equiv h (cat d (cat d x))) -> P (equiv (cat d x) k) ->
    P (budget m (cost d n) k c)

namespace Steps
variable (s : Steps P)
include s

theorem move (d a x : X) : P (equiv (cat d (pushF a x)) (pushF a (cat d x))) :=
  s.trans _ _ _ (s.swap _ _) (s.trans _ _ _ (s.cons _ _ _) (s.keep _ _ _ (s.swap _ _)))

theorem cross (g d h k : X) :
    P (equiv (cat (cat g d) (cat h k)) (cat d (cat k (cat g h)))) := by
  have left := s.lift _ _ _ _ (s.swap g d) (s.swap h k)
  have mid := s.trans _ _ _ (s.symm _ _ (s.assoc g k h))
    (s.trans _ _ _ (s.lift _ _ _ _ (s.swap g k) (s.refl h)) (s.assoc k g h))
  exact s.trans _ _ _ left (s.trans _ _ _ (s.assoc d g (cat k h))
    (s.lift _ _ _ _ (s.refl d) mid))

theorem empty : Merge P tip := by
  intro m n h c x k p input output
  have e := s.trans _ _ _ input (s.trans _ _ _ (s.unit _) output)
  exact s.exitCost _ _ _ _ (s.exchangeStep _ _ _ _ _ p e)

theorem more (b d : X) (ih : Merge P d) : Merge P (pushF (box b) d) := by
  intro m n h c x k p input output
  let a := box b
  have front := s.trans _ _ _ input (s.trans _ _ _ (s.cons _ _ _)
    (s.keep _ _ _ (s.trans _ _ _ (s.lift _ _ _ _ (s.refl d) (s.cons a d x))
      (s.move d a (cat d x)))))
  have shorter := s.contractStep _ _ _ _ _ (s.exchangeStep _ _ _ _ _ p front)
  have nextIn := s.symm _ _ (s.trans _ _ _
    (s.lift _ _ _ _ (s.refl d) (s.move d a x)) (s.move d a (cat d x)))
  have nextOut := s.trans _ _ _ (s.move d a x)
    (s.trans _ _ _ (s.symm _ _ (s.cons a d x)) output)
  exact s.moreCost _ _ _ _ _ _ (ih _ _ _ _ (pushF a x) _ shorter nextIn nextOut)

theorem share {m i j g l r d a b : X} (merge : Merge P d)
    (split : P (equiv g (cat l r))) (p : P (budget m i (cat l d) a))
    (q : P (budget m j (cat r d) b)) :
    P (budget m (cost d (next (peak i j))) (cat g d) (times a b)) :=
  merge _ _ _ _ (cat l r) _ (s.tensorStep _ _ _ _ _ _ _ p q) (s.cross l d r d)
    (s.trans _ _ _ (s.swap _ _) (s.lift _ _ _ _ (s.symm _ _ split) (s.refl d)))

end Steps

end Logic.Reasoning.Specification.Propositional.Internal
