import Init

namespace Lucifer.Quotient
/-- Binary lifting and representative induction shared by the canonical
    propositional algebra and the first-order fibers. -/
def liftPair {A : Type} {S : Setoid A} {T : Sort _} (f : A -> A -> T)
    (congr : forall {a b x y}, S.r a b -> S.r x y -> f a x = f b y)
    (u v : Quotient S) : T :=
  Quotient.liftOn u (fun a =>
    Quotient.liftOn v (f a) (fun _ _ h => congr (S.refl a) h)) (by
      intro a b h
      induction v using Quotient.inductionOn with
      | _ x => exact congr h (S.refl x))

theorem onTwo {A : Type} {S : Setoid A} {P : Quotient S -> Quotient S -> Prop}
    (h : forall a b, P (.mk S a) (.mk S b)) : forall x y, P x y := by
  intro x y
  refine Quotient.inductionOn x ?_
  intro a
  exact Quotient.inductionOn y (h a)

theorem onThree {A : Type} {S : Setoid A} {P : Quotient S -> Quotient S -> Quotient S -> Prop}
    (h : forall a b c, P (.mk S a) (.mk S b) (.mk S c)) : forall x y z, P x y z := by
  intro x y z
  refine Quotient.inductionOn x ?_
  intro a
  exact onTwo (P := P (.mk S a)) (h a) y z

end Lucifer.Quotient
