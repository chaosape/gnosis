import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostRouting

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
open Value
variable {S : Signature} {N : List (Ty S.arity)}

theorem localEval {m P G} {h : History S N P G} {g c} (p : Tree m h g c)
    {e f : Env} (eq : forall i, i < g.length -> e i = f i) :
    eval p.shape e = eval p.shape f := by
  apply Value.ext <;> apply monotone p <;> intro i hi <;> rw [eq i hi] <;> exact Value.refl _

private theorem swappedArg {m P G} {h : History S N P G} {g c} (p : Tree m h g c)
    (n) (e : Env) :
    eval p.shape (route (.swapBlocks g.length n) e) = eval p.shape (skip n e) := by
  apply localEval
  intro i hi
  rw [route_swap, ite_eq_left hi, skip, Nat.add_comm]

private theorem swappedBody {m P G} {h : History S N P G} {g a c}
    (p : Tree m h (a :: g) c) (x) (n) (e : Env) :
    eval p.shape (push x (skip n (route (.swapBlocks n g.length) e))) =
      eval p.shape (push x e) := by
  apply localEval
  rintro (_ | i) hi
  . rfl
  . rw [List.length_cons] at hi
    simp only [push, skip, route_swap]; grind

private theorem swappedTail (n m) (e : Env) :
    skip (n+m) (route (.swapBlocks n m) e) = skip n (skip m e) := by
  funext i
  simp only [skip, route_swap]; grind

theorem pay_lower (x y) : y <= pay x y := by
  intro t h
  cases t with
  | tick i => exact Covers.right _ _ i h
  | _ => exact h

/-- Simultaneous control of a reduction under later eliminations (all
    observations) and a strict drop in the top-level numerical bound. -/
def Decreases (p q : Skeleton) := forall e, pay unit (eval q e) <= eval p e

theorem Decreases.weak {p q} (d : Decreases p q) (e) : eval q e <= eval p e :=
  Value.trans (pay_lower _ _) (d e)

theorem Decreases.strict {p q} (d : Decreases p q) {e n} (h : Bound (eval p e) n) :
    Exists fun k => k < n /\ Bound (eval q e) k := by
  have lt (j) (hj : (eval q e).has (.tick j)) : 1+j <= n :=
    h _ (d e _ (.intro 1 (.intro j (.intro (.inr rfl) (.intro hj rfl)))))
  have pos := lt _ (eval q e).base
  exact .intro (n-1) (.intro (by omega) (fun j hj => by have := lt j hj; omega))

variable {P G} {h : History S N P G} {g : Context S N P G} {a b : Formula S N P G}
    {Q H} {k : History S N Q H} {d tail : Context S N Q H} {c : Formula S N Q H}

/-- The runner first cuts the argument into the function body and then
    cuts the result into the continuation. The argument and the captured
    prefix exchange places. Both cuts are accounted for simultaneously. -/
theorem application {u v} (p : Tree .full h (a :: g) b) (q : Tree .full k d u)
    (r : Tree .full k (v :: tail) c) :
    Decreases (.cut (.lolliR p.shape) (.lolliL q.shape r.shape))
      ((Skeleton.lolliR p.shape).interact (.lolliL q.shape r.shape)) := by
  intro e
  simp only [Skeleton.interact, Skeleton.consume.eq_def, Skeleton.produce, Skeleton.principal]
  simp only [eval, Skeleton.width, p.shape_width, q.shape_width, List.length_cons,
    Nat.add_sub_cancel, push, swappedArg, swappedBody, swappedTail, Value.beta (continuous_body _ _)]
  apply Covers.prefixPay (Covers.left unit (eval p.shape (push empty e)))
  exact pay_lower _ _

private theorem firstCopy (p : Tree .full h g a) (e : Env) :
    eval p.shape (copy g.length e) = eval p.shape e := by
  apply localEval
  intro i hi
  rw [copy, ite_eq_left hi]

private theorem secondCopy (p : Tree .full h g a) (e : Env) (v : Value) :
    eval p.shape (route (.front g.length) (push v (skip g.length (copy g.length e)))) =
      eval p.shape e := by
  apply localEval
  intro i hi
  rw [route_front, ite_eq_left hi, push, skip, copy, ite_eq_right (by omega), Nat.add_sub_cancel]

private theorem copyTail (n) (e : Env) (v : Value) :
    skip n (route (.front n) (push v (skip n (copy n e)))) = push v (skip n e) := by
  funext i
  cases i with
  | zero => simp [skip, route_front, push]
  | succ i =>
    simp only [skip, route_front, Nat.succ_add, push, copy]
    grind

/-- No bound on uses of either copy or on the number of captures. The
    charge for the original promotion pays for every merged assumption. -/
theorem contraction {u} (p : Tree .full h g a) (q : Tree .full k (.bang u :: .bang u :: d) c) :
    Decreases (.cut (.promote (flags g) p.shape) (.contract q.shape))
      ((Skeleton.promote (flags g) p.shape).interact (.contract q.shape)) := by
  intro e
  simp only [Skeleton.interact, Skeleton.consume.eq_def, Skeleton.produce, Skeleton.principal, contractList]
  simp only [eval, Skeleton.width, p.shape_width, flags, List.length_map, firstCopy, secondCopy,
    copyTail, push]
  have h := (Covers.refl unit).add (accounts p e)
  intro t ht
  cases t with
  | tick i => exact ((h.add (.refl _)).trans (Covers.unassoc _ _ _)) i ht
  | _ => exact ht

theorem weakening (p : Tree .full h g a) (q : Tree .full k d c) :
    Decreases (.cut (.promote (flags g) p.shape) (.weaken q.shape))
      ((Skeleton.promote (flags g) p.shape).interact (.weaken q.shape)) := by
  intro e
  simp only [Skeleton.interact, Skeleton.consume.eq_def, Skeleton.produce, Skeleton.principal, weakenList]
  simp only [eval, Skeleton.width, p.shape_width, flags, List.length_map, push]
  have h := (Covers.refl unit).add (accounts p e)
  intro t ht
  cases t with
  | tick i => exact ((h.add (.refl _)).trans (Covers.unassoc _ _ _)) i ht
  | _ => exact ht

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
