import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostProducer

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost.MELL
open Value
variable {S : Signature} {N : List (Ty S.arity)}

def place (n : Nat) (x : Value) (e : Env) : Env :=
  fun j => if j < n then e j else if j = n then x else e (j-1)

theorem place_zero (x e) : place 0 x e = push x e := by
  funext i
  cases i <;> simp [place, push]

theorem place_next (i x y e) : place (i+1) x (push y e) = push y (place i x e) := by
  funext j
  cases j with
  | zero => simp [place, push]
  | succ j =>
    cases j <;> simp [place, push] <;> grind

theorem frontPlace (n x e) : route (.front n) (push x e) = place n x e := by
  funext i
  rw [route_front, place]
  cases i <;> simp [push] <;> grind

theorem skipPlace (n x e) : skip n (place n x e) = push x (skip n e) := by
  rw [<- frontPlace, frontTail]

theorem placeEval {P G} {h : History S N P G} {g a} (p : Tree .full h g a) (x e) :
    eval p.shape (place g.length x e) = eval p.shape e := by
  rw [<- frontPlace, frontEval]

theorem reverseTwice (r : Route) : r.reverse.reverse = r := by
  induction r <;> simp [Route.reverse, *]

theorem back (n e) :
    route (.reverse (.front n)) e = push (e n) (fun j => if j < n then e j else e (j+1)) := by
  funext i
  cases i <;> simp [route, reverseTwice, Route.front_index, push] <;> grind

theorem backPlace (n x e) :
    route (.reverse (.front n)) (place n x e) = push x e := by
  rw [<- frontPlace]
  funext i
  simp only [route, reverseTwice, Route.reverse_cancel]

theorem atPlace (n) (f : Env -> Prop)
    (h : forall x e, f (place n x e)) (e) : f e := by
  have eq : place n (e n) (fun j => if j < n then e j else e (j+1)) = e := by
    funext i; simp only [place]; grind
  exact Eq.mp (congrArg f eq) (h _ _)

theorem swapTwo (n x y e) :
    route (.swapBlocks n 2) (push x (push y e)) = place n x (place n y e) := by
  funext i
  rw [route_swap]
  simp only [place]
  split
  . rename_i lt
    rw [Nat.add_comm]
    rfl
  split
  . have hi : i = n \/ i = n+1 := by omega
    rcases hi with rfl | rfl <;> simp [push]
  . have a : i = (i-2)+2 := by omega
    conv => lhs; rw [a]
    simp only [push]
    grind

private theorem residual (r : Route) (i j) :
    (r.reverse.pull (Route.skipAt (r.pull i).1 j)).1 =
      Route.skipAt i (((r.pull i).2.reverse.pull j).1) := by
  have h := Route.residual_skip r i (((r.pull i).2.reverse.pull j).1)
  rw [Route.cancel_reverse] at h
  rw [h, Route.reverse_cancel]

private theorem skipAt_place (i j x e) : place i x e (Route.skipAt i j) = e j := by
  simp only [place, Route.skipAt]; grind

theorem routePlace (r : Route) (i x e) :
    route r (place i x e) = place (r.pull i).1 x (route (r.pull i).2 e) := by
  funext j
  by_cases h : j = (r.pull i).1
  . subst j
    simp [route, place, Route.reverse_cancel]
  . have k : Exists fun t => j = Route.skipAt (r.pull i).1 t := by
      by_cases lt : j < (r.pull i).1
      . exact .intro j (by simp [Route.skipAt, lt])
      . exact .intro (j-1) (by unfold Route.skipAt; split <;> omega)
    let .intro t eq := k
    rw [eq, skipAt_place, route, residual, skipAt_place]; rfl

theorem skipUnder (n r e) : skip n (route (.under n r) e) = route r (skip n e) := by
  funext i
  rw [skip, route_under, route, skip]
  grind

theorem underEval {P G} {h : History S N P G} {g a} (p : Tree .full h g a) (r e) :
    eval p.shape (route (.under g.length r) e) = eval p.shape e := by
  apply localEval
  intro i hi
  rw [route_under, ite_eq_left hi]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost.MELL
