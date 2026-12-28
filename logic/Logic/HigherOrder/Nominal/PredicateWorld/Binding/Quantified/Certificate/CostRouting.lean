import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostCharges
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.EvidenceCost

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
open Value
variable {S : Signature} {N : List (Ty S.arity)}

private theorem swapIndex (n m i) :
    ((Route.swapBlocks n m).reverse.pull i).1 =
      if i < n then m+i else if i < n+m then i-n else i := by
  have h := Route.cancel_reverse (.swapBlocks n m) i
  rw [Route.swap_index] at h
  grind

private theorem underReverse (n r) :
    (Route.under n r).reverse = .under n r.reverse := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Route.under, Route.reverse_keep, ih]; rfl

theorem route_swap (n m) (e : Env) (i) :
    route (.swapBlocks n m) e i =
      if i < n then e (m+i) else if i < n+m then e (i-n) else e i := by
  simp only [route, swapIndex]
  grind

theorem route_front (n) (e : Env) (i) :
    route (.front n) e i =
      if i < n then e (i+1) else if i = n then e 0 else e i := by
  simp only [route, Route.back_index]
  grind

theorem route_under (n r) (e : Env) (i) :
    route (.under n r) e i =
      if i < n then e i else e (n+(r.reverse.pull (i-n)).1) := by
  simp only [route, underReverse, Route.under_index]
  grind

def copy (n : Nat) (e : Env) : Env := fun i => if i < n then e i else e (i-n)

private theorem behind (n) (e : Env) :
    route (.swapBlocks 1 n) (route (.under n (.swapBlocks 1 n))
      (copy n (route (.front n) e))) =
    fun i => if i <= n then e i else e (i-n) := by
  funext i
  simp only [route, swapIndex, underReverse, Route.under_index, copy, Route.back_index]
  grind

private theorem adjacent (n) (e : Env) :
    route (.keep (.front n)) (push (e 0) (fun i => if i <= n then e i else e (i-n))) =
      copy (n+1) e := by
  funext i
  cases i with
  | zero => simp [route, Route.reverse_keep, Route.pull_keep_zero, push, copy]
  | succ i =>
    simp only [route, Route.reverse_keep, Route.pull_keep_succ, push, Route.back_index, copy]
    grind

private theorem tailCharge (n) (e : Env) :
    total n (route (.front n) e) = total n (skip 1 e) := by
  apply Value.ext <;> apply total_mono <;> intro i hi <;>
    rw [route_front, ite_eq_left hi] <;> exact Value.refl _

theorem pay_empty (v : Value) : pay empty v = v := by
  apply Value.ext
  . intro t h
    cases t with
    | tick n =>
      let .intro i (.intro j (.intro hi (.intro hj eq))) := h
      have := empty_bound _ hi
      rw [show n = j by omega]
      exact hj
    | _ => exact h
  . intro t h
    cases t with
    | tick n => exact Covers.right _ _ n h
    | _ => exact h

theorem pay_swap (x y z) : pay x (pay y z) = pay y (pay x z) := by
  apply Value.ext <;> intro t h <;> cases t
  all_goals first | exact h | exact Covers.swap _ _ _ _ h

theorem pay_assoc (x y z) : pay x (pay y z) = pay (pay x y) z := by
  apply Value.ext <;> intro t h <;> cases t
  all_goals first | exact h | exact Covers.assoc _ _ _ _ h | exact Covers.unassoc _ _ _ _ h

/-- The runner recursively merges two equal-length prefixes using
    exchanges. Both the pure and boxed contractions charge one input. -/
theorem contractList (bs : List Bool) (p : Skeleton) (e : Env) :
    eval (Skeleton.contractList bs p) e = pay (total bs.length e) (eval p (copy bs.length e)) := by
  induction bs generalizing p e with
  | nil =>
    rw [List.length_nil, total, pay_empty]
    have h : copy 0 e = e := by funext i; simp [copy]
    rw [h]; rfl
  | cons b bs ih =>
    cases b <;>
      simp only [Skeleton.contractList, eval, Bool.false_eq_true, ite_false, ite_true,
        ih, behind, Nat.zero_le, adjacent, tailCharge, List.length_cons, total] <;>
      rw [pay_swap, pay_assoc]

theorem weakenList (bs : List Bool) (p : Skeleton) (e : Env) :
    eval (Skeleton.weakenList bs p) e = pay (total bs.length e) (eval p (skip bs.length e)) := by
  induction bs generalizing e with
  | nil => rw [List.length_nil, total, pay_empty]; rfl
  | cons b bs ih =>
    cases b <;> simp only [Skeleton.weakenList, eval, ih, List.length_cons, total, pay_assoc] <;> rfl

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
