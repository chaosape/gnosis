import Lucifer.Semantics.Resource

namespace Lucifer.FirstOrder.Lists

/-- The least relation closed under the two positive constructor clauses. -/
def listResource (R : ResourceModel) {E : Type} (P : E -> R.pcm.Pred) :
    List E -> R.pcm.Pred
  | [] => R.discard
  | x :: xs => R.pcm.star (P x) (listResource R P xs)

/-- Element order is invisible to the resource predicate for ListOf. -/
theorem listResourcePerm (R : ResourceModel) {E : Type} (P : E -> R.pcm.Pred)
    {xs ys : List E} (perm : xs.Perm ys) : listResource R P xs = listResource R P ys := by
  induction perm with
  | nil => rfl
  | cons x _ ih => rw [listResource, listResource, ih]
  | swap x y xs =>
    simp only [listResource]
    rw [<- R.pcm.star_assoc, R.pcm.star_comm (P y), R.pcm.star_assoc]
  | trans _ _ ih jh => exact ih.trans jh

theorem listResourceLeast (R : ResourceModel) {E : Type} (P : E -> R.pcm.Pred)
    (I : List E -> R.pcm.Pred)
    (base : forall r, R.discard r -> I [] r)
    (step : forall x xs a b r, R.pcm.Join a b r -> P x a -> I xs b -> I (x :: xs) r) :
    forall xs r, listResource R P xs r -> I xs r := by
  intro xs
  induction xs with
  | nil => exact base
  | cons x xs ih =>
    intro r h
    exact R.pcm.starCases h (fun a b j hp ht => step x xs a b r j hp (ih b ht))

end Lucifer.FirstOrder.Lists
