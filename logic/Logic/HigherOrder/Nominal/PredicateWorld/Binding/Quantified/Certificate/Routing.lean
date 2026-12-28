import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Focus
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FactTransport

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Exchange with formula labels and the length of the untouched suffix
    erased. The order of swaps is retained even for repeated formulas. -/
inductive Route where
  | nil
  | cons (r : Route)
  | swap
  | trans (r s : Route)

namespace Route

def keep : Route -> Route
  | .nil => .nil
  | r => .cons r

def under : Nat -> Route -> Route
  | 0, r => r
  | n+1, r => keep (under n r)

def front : Nat -> Route
  | 0 => .nil
  | n+1 => .trans (keep (front n)) .swap

def reverse : Route -> Route
  | .nil => .nil
  | .cons r => .cons r.reverse
  | .swap => .swap
  | .trans r s => .trans s.reverse r.reverse

def swapBlocks : Nat -> Nat -> Route
  | 0, _ => .nil
  | n+1, m => .trans (keep (swapBlocks n m)) (front m).reverse

def pull : Route -> Nat -> Prod Nat Route
  | .nil, i => (i, .nil)
  | .cons r, 0 => (0, r)
  | .cons r, i+1 => ((r.pull i).1 + 1, keep (r.pull i).2)
  | .swap, 0 => (1, .nil)
  | .swap, 1 => (0, .nil)
  | .swap, i+2 => (i+2, .swap)
  | .trans r s, i =>
    let right := s.pull i
    let left := r.pull right.1
    (left.1, .trans left.2 right.2)

theorem pull_keep_zero (r : Route) : (keep r).pull 0 = (0, r) := by cases r <;> rfl
theorem pull_keep_succ (r : Route) (i : Nat) :
    (keep r).pull (i+1) = ((r.pull i).1 + 1, keep (r.pull i).2) := by cases r <;> rfl
theorem reverse_keep (r : Route) : (keep r).reverse = keep r.reverse := by cases r <;> rfl

end Route

theorem Route.front_at_zero (n : Nat) : ((Route.front n).pull 0).1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (((Route.keep (Route.front n)).pull 1).1) = n + 1
    rw [Route.pull_keep_succ, ih]


variable {X Y : Type} {xs ys rest : List X} {a : X}

def Permutation.route {xs ys : List X} : Permutation xs ys -> Route
  | .nil => .nil
  | .cons _ p => .keep p.route
  | .swap _ _ _ => .swap
  | .trans p q => .trans p.route q.route

def Focus.index {xs rest : List X} : Focus a xs rest -> Nat
  | .head => 0
  | .tail f => f.index + 1

theorem Permutation.route_map (p : Permutation xs ys) (f : X -> Y) :
    (p.map f).route = p.route := by
  induction p <;> simp [Permutation.map, route, *]

theorem Permutation.route_refl (xs : List X) : (reflexive xs).route = .nil := by
  induction xs <;> simp [reflexive, route, *, Route.keep]

theorem Permutation.route_pullFront (a : X) (xs ys : List X) :
    (pullFront a xs ys).route = .front xs.length := by
  induction xs <;> simp [pullFront, route_refl, route, Route.front, *]

theorem Permutation.route_right (p : Permutation xs ys) (zs : List X) :
    (p.appendRight zs).route = p.route := by
  induction p <;> simp [appendRight, route_refl, route, *]

theorem Permutation.route_left (p : Permutation xs ys) (zs : List X) :
    (p.appendLeft zs).route = .under zs.length p.route := by
  induction zs <;> simp [appendLeft, route, Route.under, *]

theorem Permutation.route_reverse (p : Permutation xs ys) :
    p.reverse.route = p.route.reverse := by
  induction p <;> simp [reverse, route, Route.reverse_keep, Route.reverse, *]

private theorem routeReverse (p : Permutation xs ys) :
    (Permutation.appendComm.reverse p).route = p.route.reverse := by
  induction p <;> simp [Permutation.appendComm.reverse, Permutation.route,
    Route.reverse_keep, Route.reverse, *]

private theorem routeCast {zs : List X} (p : Permutation xs ys) (e : ys = zs) :
    (Eq.ndrec (motive := fun ys => Permutation xs ys) p e).route = p.route := by
  cases e
  rfl

theorem Permutation.route_comm (xs ys : List X) :
    (appendComm xs ys).route = .swapBlocks xs.length ys.length := by
  induction xs <;> simp [appendComm, routeCast, route_refl, routeReverse, route,
    route_pullFront, Route.swapBlocks, *]

private theorem routeHEq {xs' ys' : List X} (p : Permutation xs ys) (q : Permutation xs' ys')
    (ex : xs = xs') (ey : ys = ys') (e : HEq p q) : p.route = q.route := by
  cases ex
  cases ey
  exact congrArg _ (eq_of_heq e)

theorem Permutation.route_swapPrefix (xs ys zs : List X) :
    (swapPrefix xs ys zs).route = .swapBlocks xs.length ys.length := by
  unfold swapPrefix
  refine Eq.trans (routeHEq _ ((appendComm xs ys).appendRight zs)
    (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm (cast_heq _ _)) ?_
  rw [route_right, route_comm]

theorem Permutation.route_interleave (xs ys zs ws : List X) :
    (interleave xs ys zs ws).route =
      .under xs.length (.swapBlocks ys.length zs.length) := by
  unfold interleave
  refine Eq.trans (routeHEq _ ((swapPrefix ys zs ws).appendLeft xs)
    (List.append_assoc _ _ _) (List.append_assoc _ _ _) (cast_heq _ _)) ?_
  rw [route_left, route_swapPrefix]

theorem Focus.index_map (f : Focus a xs rest) (fn : X -> Y) :
    (f.map fn).index = f.index := by induction f <;> simp [map, index, *]

theorem Focus.index_left (f : Focus a xs rest) (zs : List X) :
    (f.appendLeft zs).index = zs.length + f.index := by
  induction zs <;> simp [appendLeft, index, Nat.succ_add, *]

theorem Focus.index_right (f : Focus a xs rest) (zs : List X) :
    (f.appendRight zs).index = f.index := by induction f <;> simp [appendRight, index, *]

theorem Focus.route_front (f : Focus a xs rest) : f.front.route = .front f.index := by
  induction f <;> simp [front, index, Route.front, Permutation.route_refl, Permutation.route, *]

theorem Permutation.route_pull (p : Permutation xs ys) (f : Focus a ys rest) :
    p.route.pull f.index = ((p.pullback f).selected.index, (p.pullback f).exchange.route) := by
  induction p generalizing rest with
  | nil => cases f
  | cons _ p ih =>
    cases f with
    | head => exact Route.pull_keep_zero p.route
    | tail f =>
      change (Route.keep p.route).pull (f.index + 1) = ((p.pullback f).selected.index + 1,
        Route.keep (p.pullback f).exchange.route)
      rw [Route.pull_keep_succ, ih]
  | swap b c xs =>
    cases f with
    | head => exact Prod.ext rfl (route_refl (c :: xs)).symm
    | tail f =>
      cases f with
      | head => exact Prod.ext rfl (route_refl (b :: xs)).symm
      | tail => rfl
  | trans p q ih jh =>
    simp [route, Route.pull, pullback, jh, ih]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
