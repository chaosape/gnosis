import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostOrder

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
open Value
variable {S : Signature} {N : List (Ty S.arity)}

def Covers (x y : Value) := forall n, y.has (.tick n) -> x.has (.tick n)
namespace Covers

variable {a b c d : Value}

theorem refl (x : Value) : Covers x x := fun _ h => h
theorem of_le (h : a <= b) : Covers b a := fun _ => h _
theorem trans (h : Covers a b) (k : Covers b c) : Covers a c := fun i hi => h i (k i hi)
theorem zero (x : Value) : Covers x empty := by
  intro n hn
  have e : n = 0 := Nat.eq_zero_of_le_zero (empty_bound _ hn)
  rw [e]; exact x.base

theorem left (a b : Value) : Covers (pay a b) a :=
  fun i hi => .intro i (.intro 0 (.intro hi (.intro b.base rfl)))

theorem right (a b : Value) : Covers (pay a b) b :=
  fun i hi => .intro 0 (.intro i (.intro a.base (.intro hi (Nat.zero_add _).symm)))

theorem add (h : Covers a b) (k : Covers c d) : Covers (pay a c) (pay b d) := by
  intro n hn
  let .intro i (.intro j (.intro hi (.intro hj eq))) := hn
  exact .intro i (.intro j (.intro (h _ hi) (.intro (k _ hj) eq)))

theorem both (h : Covers a b) (k : Covers c d) : Covers (pair a c) (pay b d) := h.add k

theorem prefixPay (h : Covers a b) (k : c <= d) : pay b c <= pay a d := by
  intro t ht
  cases t with
  | tick n => exact (h.add (of_le k)) n ht
  | _ => exact k _ ht

theorem assoc (x y z) : Covers (pay x (pay y z)) (pay (pay x y) z) := by
  intro n hn
  let .intro i (.intro j (.intro hi (.intro hj eq))) := hn
  let .intro r (.intro s (.intro hr (.intro hs ei))) := hi
  exact .intro r (.intro (s+j) (.intro hr (.intro
    (.intro s (.intro j (.intro hs (.intro hj rfl)))) (by omega))))

theorem unassoc (x y z) : Covers (pay (pay x y) z) (pay x (pay y z)) := by
  intro n hn
  let .intro i (.intro j (.intro hi (.intro hj eq))) := hn
  let .intro r (.intro s (.intro hr (.intro hs ej))) := hj
  exact .intro (i+r) (.intro s (.intro
    (.intro i (.intro r (.intro hi (.intro hr rfl)))) (.intro hs (by omega))))

theorem swap (x y z) : Covers (pay x (pay y z)) (pay y (pay x z)) := by
  intro n hn
  let .intro i (.intro j (.intro hi (.intro hj eq))) := hn
  let .intro r (.intro s (.intro hr (.intro hs ej))) := hj
  exact .intro r (.intro (i+s) (.intro hr (.intro
    (.intro i (.intro s (.intro hi (.intro hs rfl)))) (by omega))))

theorem split (n m) (e) : Covers (pay (total n e) (total m (skip n e))) (total (n+m) e) := by
  induction n generalizing e with
  | zero => rw [Nat.zero_add]; exact right _ _
  | succ n ih =>
    rw [Nat.succ_add]
    exact (unassoc _ _ _).trans ((refl (e 0)).add (ih (skip 1 e)))

theorem combine (n m) (e) : Covers (total (n+m) e) (pay (total n e) (total m (skip n e))) := by
  induction n generalizing e with
  | zero =>
    rw [Nat.zero_add]
    intro i hi
    let .intro r (.intro s (.intro hr (.intro hs eq))) := hi
    have := empty_bound _ hr
    have e' : i = s := by omega
    rw [e']; exact hs
  | succ n ih =>
    rw [Nat.succ_add]
    exact ((refl (e 0)).add (ih (skip 1 e))).trans (assoc _ _ _)

theorem exchange {X : Type} {g d : List X} (r : Permutation g d) (e : Env) :
    Covers (total g.length (route r.route e)) (total d.length e) := by
  induction r generalizing e with
  | nil => exact refl _
  | cons _ p ih =>
    have l : route (Route.keep p.route) e 0 = e 0 := by
      simp only [route, Route.reverse_keep, Route.pull_keep_zero]
    have t : skip 1 (route (Route.keep p.route) e) = route p.route (skip 1 e) := by
      funext i
      simp only [route, skip, Route.reverse_keep, Route.pull_keep_succ]
    simp only [List.length_cons, total, Permutation.route, l, t]
    exact (refl _).add (ih _)
  | swap _ _ g => exact swap (e 1) (e 0) (total g.length (skip 1 (skip 1 e)))
  | trans _ _ ih jh => exact (ih _).trans (jh e)

end Covers

/-- Every input charge survives, even at a discarded hypothesis, a
    contradictory prefix or the neutral test of an abstraction. -/
theorem accounts {m P G} {h : History S N P G} {g c} (p : Tree m h g c) (e : Env) :
    Covers (eval p.shape e) (total g.length e) := by
  induction p generalizing e with
  | id =>
    intro n hn
    let .intro i (.intro j (.intro hi (.intro hj eq))) := hn
    have := empty_bound _ hj
    have ij : n = i := by omega
    rw [ij]; exact hi
  | exchange r _ ih => exact (ih _).trans (.exchange r e)
  | oneR => exact .refl _
  | oneL _ ih | weaken _ ih | factL _ _ ih => exact (Covers.refl (e 0)).add (ih _)
  | tensorR p _ ih jh =>
    rw [List.length_append, Tree.shape, eval, p.shape_width]
    exact ((ih e).both (jh _)).trans (.split _ _ _)
  | tensorL _ ih =>
    exact (Covers.refl (e 0)).add ((ih _).trans
      ((Covers.right _ _).trans (Covers.right _ _)))
  | lolliR _ ih => exact (Covers.right unit _).trans ((ih (push empty e)).trans (.right _ _))
  | lolliL p _ ih jh =>
    rw [Tree.shape, eval, p.shape_width, List.cons_append, List.length_cons, List.length_append]
    exact (Covers.refl (e 0)).add (((ih (skip 1 e)).add
      ((jh _).trans (.right _ _))).trans (.split _ _ _))
  | withR _ q ih _ => exact (Covers.left _ (eval q.shape e)).trans (ih e)
  | withL1 _ ih | withL2 _ ih => exact (Covers.refl (e 0)).add ((ih _).trans (.right _ _))
  | plusR1 _ ih => exact (Covers.left _ empty).trans (ih e)
  | plusR2 _ ih => exact (Covers.right empty _).trans (ih e)
  | plusL _ _ ih _ =>
    apply (Covers.refl (e 0)).add
    intro n hn
    exact .inl ((ih _).trans (.right _ _) n hn)
  | topR | zeroL => exact .refl _
  | facts _ => rw [List.length_map]; exact .refl _
  | absurdFacts _ => rw [List.length_append, List.length_map]; exact .refl _
  | promote _ ih => exact (Covers.right unit _).trans (ih e)
  | derelict _ ih | allL _ _ ih | exR _ _ ih | allPredL _ _ ih | factR _ _ ih => exact ih e
  | allR _ ih | allPredR _ ih | exL _ ih | blockR _ ih | blockL _ ih =>
    simpa only [Tree.shape, eval, weakenTerm, weakenPredicate, List.length_cons,
      List.length_append, List.length_map] using ih e
  | contract _ ih | contractFact _ _ ih =>
    exact (Covers.right (e 0) _).trans ((ih _).trans (.right _ _))
  | exPredR _ _ ih => exact ih e
  | exPredL p ih =>
    have h := ih (push empty (skip 1 e))
    simp only [List.length_cons, weakenPredicate, List.length_map] at h
    exact (Covers.refl (e 0)).add (fun n hn => .inl (h.trans (.right _ _) n hn))
  | cut p _ ih jh =>
    rw [List.length_append, Tree.shape, eval, p.shape_width]
    exact (jh _).trans (((ih e).add (.refl _)).trans (.split _ _ _))
  | rewrite _ _ ih =>
    rw [List.length_append, List.length_map]
    exact ((Covers.refl _).add (ih _)).trans (.split _ _ _)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
