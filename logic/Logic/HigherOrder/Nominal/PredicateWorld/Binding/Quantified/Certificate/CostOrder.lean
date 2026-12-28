import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostAdequacy

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
open Value
variable {S : Signature} {N : List (Ty S.arity)}

/-- Only the first n positions are available to a certificate of width n.
    The unused suffix can be different on the two sides of a reduction. -/
def Below (n : Nat) (e f : Env) := forall i, i < n -> e i <= f i

namespace Below
variable {e f : Env} {n m : Nat}

theorem head (h : Below (n+1) e f) : e 0 <= f 0 := h 0 (by omega)
theorem tail (h : Below (n+1) e f) : Below n (skip 1 e) (skip 1 f) :=
  fun i hi => h (i+1) (by omega)

theorem cons (h : Below n e f) {x y} (a : x <= y) : Below (n+1) (push x e) (push y f) := by
  rintro (_ | i) hi
  . exact a
  . exact h i (by omega)

theorem first (h : Below (n+m) e f) : Below n e f := fun i hi => h i (by omega)
theorem rest (h : Below (n+m) e f) : Below m (skip n e) (skip n f) :=
  fun i hi => h (i+n) (by omega)

theorem exchange {X : Type} {a b : List X} (r : Permutation a b) (h : Below b.length e f) :
    Below a.length (route r.route e) (route r.route f) := by
  induction r generalizing e f with
  | nil => exact h
  | cons a r ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [route, Permutation.route, Route.reverse_keep, Route.pull_keep_zero]
      exact h.head
    | succ i =>
      simp only [route, Permutation.route, Route.reverse_keep, Route.pull_keep_succ]
      exact ih h.tail i (Nat.lt_of_succ_lt_succ hi)
  | swap =>
    intro i hi
    apply h
    cases i with
    | zero => simp [Permutation.route, Route.reverse, Route.pull]
    | succ i =>
      cases i with
      | zero => simp [Permutation.route, Route.reverse, Route.pull]
      | succ i => exact hi
  | trans _ _ ih jh => exact ih (jh h)

end Below

theorem pay_mono {x y u v : Value} (a : x <= y) (b : u <= v) : pay x u <= pay y v := by
  intro t h
  cases t with
  | tick n =>
    let .intro i (.intro j (.intro hi (.intro hj eq))) := h
    exact .intro i (.intro j (.intro (a _ hi) (.intro (b _ hj) eq)))
  | _ => exact b _ h

theorem pair_mono {x y u v : Value} (a : x <= y) (b : u <= v) : pair x u <= pair y v := by
  intro t
  cases t with
  | left t => exact a _
  | right t => exact b _
  | tick n => exact pay_mono a b (.tick n)
  | call _ _ | witness _ => exact id

theorem project_mono {x y : Value} (tag) (a : x <= y) : project tag x <= project tag y :=
  fun _ h => h.imp_right (a _)

theorem lam_mono {f g : Value -> Value} (a : forall x, f x <= g x) : lam f <= lam g := by
  intro t
  cases t with
  | call s t => exact a _ t
  | tick n => exact pay_mono (Value.refl _) (a empty) (.tick n)
  | _ => exact id

theorem total_mono {n e f} (h : Below n e f) : total n e <= total n f := by
  induction n generalizing e f with
  | zero => exact Value.refl _
  | succ n ih => exact pay_mono h.head (ih h.tail)

theorem monotone {m P G} {h : History S N P G} {g c} (p : Tree m h g c)
    {e f} (b : Below g.length e f) : eval p.shape e <= eval p.shape f := by
  induction p generalizing e f with
  | id => exact b.head
  | exchange r _ ih => exact ih (b.exchange r)
  | oneR => exact Value.refl _
  | oneL _ ih | weaken _ ih | factL _ _ ih => exact pay_mono b.head (ih b.tail)
  | tensorR p _ ih jh =>
    rw [List.length_append] at b
    simp only [Tree.shape, eval, p.shape_width]
    exact pair_mono (ih b.first) (jh b.rest)
  | tensorL _ ih => exact pay_mono b.head (ih
      ((b.tail.cons (project_mono .right b.head)).cons (project_mono .left b.head)))
  | lolliR _ ih => exact lam_mono (fun x => ih (b.cons (Value.refl x)))
  | lolliL p _ ih jh =>
    rw [List.cons_append, List.length_cons, List.length_append] at b
    simp only [Tree.shape, eval, p.shape_width]
    have a := ih b.tail.first
    exact pay_mono b.head (pay_mono a (jh (b.tail.rest.cons (app_mono b.head a))))
  | withR _ _ ih jh => exact pair_mono (ih b) (jh b)
  | withL1 _ ih => exact pay_mono b.head (ih (b.tail.cons (project_mono .left b.head)))
  | withL2 _ ih => exact pay_mono b.head (ih (b.tail.cons (project_mono .right b.head)))
  | plusR1 _ ih => exact pair_mono (ih b) (Value.refl _)
  | plusR2 _ ih => exact pair_mono (Value.refl _) (ih b)
  | plusL _ _ ih jh =>
    exact pay_mono b.head (fun t a => a.imp
      (ih (b.tail.cons (project_mono .left b.head)) t)
      (jh (b.tail.cons (project_mono .right b.head)) t))
  | topR | zeroL => exact total_mono b
  | facts _ => rw [List.length_map] at b; exact total_mono b
  | absurdFacts _ => rw [List.length_append, List.length_map] at b; exact total_mono b
  | promote _ ih => exact pay_mono (Value.refl _) (ih b)
  | derelict _ ih | allL _ _ ih | exR _ _ ih | allPredL _ _ ih | factR _ _ ih => exact ih b
  | allR _ ih | allPredR _ ih | exL _ ih | blockR _ ih | blockL _ ih =>
    apply ih
    try simp only [List.length_cons, List.length_append, List.length_map] at b
    simpa only [weakenTerm, weakenPredicate, List.length_cons,
      List.length_append, List.length_map] using b
  | contract _ ih | contractFact _ _ ih => exact pay_mono b.head (ih (b.cons b.head))
  | exPredR _ _ ih => exact pack_mono (ih b)
  | exPredL _ ih =>
    apply pay_mono b.head
    apply observe_mono b.head
    intro v
    apply ih
    rw [List.length_cons, weakenPredicate, List.length_map]
    exact b.tail.cons (Value.refl v)
  | cut p _ ih jh =>
    rw [List.length_append] at b
    simp only [Tree.shape, eval, p.shape_width]
    exact jh (b.rest.cons (ih b.first))
  | rewrite _ _ ih =>
    rw [List.length_append, List.length_map] at b
    exact pay_mono (total_mono b.first) (ih b.rest)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
