import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostPrincipal

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
open Value
variable {S : Signature} {N : List (Ty S.arity)}

/-- The larger environment supplies an extra cost at one input. All
    observations at every other input are preserved. -/
structure Gain (n : Nat) (z : Value) (e f : Env) : Prop where
  below : Below n e f
  extra : Exists fun i => i < n /\ pay z (e i) <= f i

namespace Gain
variable {n m : Nat} {e f : Env} {z : Value}

theorem head {x y} (h : Below n e f) (a : pay z x <= y) : Gain (n+1) z (push x e) (push y f) :=
  .mk (h.cons (Value.trans (pay_lower _ _) a)) (.intro 0 (.intro (by omega) a))

theorem cons {x y} (h : Gain n z e f) (a : x <= y) : Gain (n+1) z (push x e) (push y f) := by
  let .intro i (.intro hi b) := h.extra
  exact .mk (h.below.cons a) (.intro (i+1) (.intro (by omega) b))

theorem casesCons (h : Gain (n+1) z e f) :
    pay z (e 0) <= f 0 \/ Gain n z (skip 1 e) (skip 1 f) := by
  let .intro i (.intro hi b) := h.extra
  cases i with
  | zero => exact .inl b
  | succ i => exact .inr (.mk h.below.tail (.intro i (.intro (by omega) b)))

theorem casesAppend (h : Gain (n+m) z e f) :
    Gain n z e f \/ Gain m z (skip n e) (skip n f) := by
  let .intro i (.intro hi b) := h.extra
  by_cases a : i < n
  . exact .inl (.mk h.below.first (.intro i (.intro a b)))
  . refine .inr (.mk h.below.rest (.intro (i-n) (.intro (by omega) ?_)))
    rw [skip, skip, Nat.sub_add_cancel (by omega)]
    exact b

theorem exchange {X : Type} {g d : List X} (r : Permutation g d) (h : Gain d.length z e f) :
    Gain g.length z (route r.route e) (route r.route f) := by
  induction r generalizing e f with
  | nil => exact h
  | trans _ _ ih jh => exact ih (jh h)
  | cons _ r ih =>
    refine .mk (h.below.exchange _) ?_
    cases h.casesCons with
    | inl a =>
      refine .intro 0 (.intro (Nat.zero_lt_succ _) ?_)
      simp only [route, Permutation.route, Route.reverse_keep, Route.pull_keep_zero]
      exact a
    | inr t =>
      let .intro i (.intro hi a) := (ih t).extra
      refine .intro (i+1) (.intro (Nat.succ_lt_succ hi) ?_)
      simp only [route, Permutation.route, Route.reverse_keep, Route.pull_keep_succ]
      exact a
  | swap =>
    refine .mk (h.below.exchange _) ?_
    let .intro i (.intro hi a) := h.extra
    cases i with
    | zero => exact .intro 1 (.intro (Nat.succ_lt_succ (Nat.zero_lt_succ _)) a)
    | succ i =>
      cases i with
      | zero => exact .intro 0 (.intro (Nat.zero_lt_succ _) a)
      | succ i => exact .intro (i+2) (.intro hi a)
end Gain

variable {x y z a b : Value}

theorem pay_left (h : pay z x <= y) (k : a <= b) : pay z (pay x a) <= pay y b := by
  rw [pay_assoc]
  exact pay_mono h k

theorem pay_right (h : x <= y) (k : pay z a <= b) : pay z (pay x a) <= pay y b := by
  rw [pay_swap]
  exact pay_mono h k

private theorem pay_pair (h : x <= y) (k : a <= b)
    (d : pay z x <= y \/ pay z a <= b) : pay z (pair x a) <= pair y b := by
  intro t ht
  cases t with
  | tick n =>
    cases d with
    | inl l => exact pay_left l k (.tick n) ht
    | inr r => exact pay_right h r (.tick n) ht
  | _ => exact pair_mono h k _ ht

private theorem pay_lam {F G : Value -> Value} (h : forall x, pay z (F x) <= G x) :
    pay z (lam F) <= lam G := by
  intro t ht
  cases t with
  | tick n => exact pay_right (Value.refl unit) (h empty) (.tick n) ht
  | call s t => exact Value.trans (pay_lower _ _) (h (sample s)) t ht
  | _ => contradiction

private theorem pay_join (h : pay z x <= y) (k : pay z a <= b) :
    pay z (join x a) <= join y b := by
  intro t ht
  cases t with
  | tick n =>
    let .intro i (.intro j (.intro hi (.intro hj eq))) := ht
    cases hj with
    | inl l => exact .inl (h _ (.intro i (.intro j (.intro hi (.intro l eq)))))
    | inr r => exact .inr (k _ (.intro i (.intro j (.intro hi (.intro r eq)))))
  | _ => exact ht.imp (Value.trans (pay_lower _ _) h _) (Value.trans (pay_lower _ _) k _)

theorem gain_total {n e f} (h : Gain n z e f) : pay z (total n e) <= total n f := by
  induction n generalizing e f with
  | zero =>
    let .intro _ (.intro lt _) := h.extra
    omega
  | succ n ih =>
    cases h.casesCons with
    | inl l => exact pay_left l (total_mono h.below.tail)
    | inr r => exact pay_right h.below.head (ih r)

theorem pack_gain (h : pay z x <= y) : pay z (pack x) <= pack y := by
  intro t a
  cases t with
  | tick n => exact h (.tick n) a
  | _ => exact pack_mono (Value.trans (pay_lower _ _) h) _ a

theorem observe_gain {F G : Value -> Value} (v : Value)
    (h : forall u, pay z (F u) <= G u) : pay z (observe v F) <= observe v G := by
  intro t a
  cases t with
  | tick n =>
    let .intro i (.intro j (.intro hi (.intro hj eq))) := a
    cases hj with
    | inl l => exact .inl (h _ _ (.intro i (.intro j (.intro hi (.intro l eq)))))
    | inr r =>
      let .intro s (.intro hs ht) := r
      exact .inr (.intro s (.intro hs (h _ _ (.intro i (.intro j (.intro hi (.intro ht eq)))))))
  | _ => exact observe_mono (Value.refl v) (fun u => Value.trans (pay_lower _ _) (h u)) _ a

/-- Propagate one extra charge through any occurrence, including an
    argument to a function, either copy, and a capture of another cut. -/
theorem gain {m P G} {h : History S N P G} {g c} (p : Tree m h g c)
    {e f} (b : Gain g.length z e f) : pay z (eval p.shape e) <= eval p.shape f := by
  induction p generalizing e f with
  | id =>
    let .intro i (.intro hi a) := b.extra
    rw [List.length_cons, List.length_nil] at hi
    have : i = 0 := by omega
    subst i; exact a
  | exchange r _ ih => exact ih (b.exchange r)
  | oneR =>
    let .intro _ (.intro hi _) := b.extra
    cases hi
  | oneL p ih | weaken p ih | factL _ p ih =>
    cases b.casesCons with
    | inl l => exact pay_left l (monotone p b.below.tail)
    | inr r => exact pay_right b.below.head (ih r)
  | tensorR p q ih jh =>
    rw [List.length_append] at b
    simp only [Tree.shape, eval, p.shape_width]
    exact pay_pair (monotone p b.below.first) (monotone q b.below.rest)
      (b.casesAppend.imp ih jh)
  | tensorL p ih =>
    have t := (b.below.tail.cons (project_mono .right b.below.head)).cons
      (project_mono .left b.below.head)
    cases b.casesCons with
    | inl l => exact pay_left l (monotone p t)
    | inr r => exact pay_right b.below.head (ih
        ((r.cons (project_mono .right b.below.head)).cons (project_mono .left b.below.head)))
  | lolliR _ ih => exact pay_lam (fun v => ih (b.cons (Value.refl v)))
  | lolliL p q ih jh =>
    rw [List.cons_append, List.length_cons, List.length_append] at b
    simp only [Tree.shape, eval, p.shape_width]
    have l := monotone p b.below.tail.first
    have t := app_mono b.below.head l
    have r := monotone q (b.below.tail.rest.cons t)
    cases b.casesCons with
    | inl d => exact pay_left d (pay_mono l r)
    | inr a =>
      apply pay_right b.below.head
      cases a.casesAppend with
      | inl d => exact pay_left (ih d) r
      | inr d => exact pay_right l (jh (d.cons t))
  | withR p q ih _ => exact pay_pair (monotone p b.below) (monotone q b.below) (.inl (ih b))
  | withL1 p ih | withL2 p ih =>
    cases b.casesCons with
    | inl l => exact pay_left l (monotone p (b.below.tail.cons (project_mono _ b.below.head)))
    | inr r => exact pay_right b.below.head (ih (r.cons (project_mono _ b.below.head)))
  | plusR1 p ih => exact pay_pair (monotone p b.below) (Value.refl _) (.inl (ih b))
  | plusR2 p ih => exact pay_pair (Value.refl _) (monotone p b.below) (.inr (ih b))
  | plusL p q ih jh =>
    cases b.casesCons with
    | inl l => exact pay_left l (fun t a => a.imp
        (monotone p (b.below.tail.cons (project_mono .left b.below.head)) t)
        (monotone q (b.below.tail.cons (project_mono .right b.below.head)) t))
    | inr r => exact pay_right b.below.head (pay_join
        (ih (r.cons (project_mono .left b.below.head)))
        (jh (r.cons (project_mono .right b.below.head))))
  | topR | zeroL => exact gain_total b
  | facts _ => rw [List.length_map] at b; exact gain_total b
  | absurdFacts _ => rw [List.length_append, List.length_map] at b; exact gain_total b
  | promote _ ih => exact pay_right (Value.refl _) (ih b)
  | derelict _ ih | allL _ _ ih | exR _ _ ih | allPredL _ _ ih | factR _ _ ih => exact ih b
  | allR _ ih | allPredR _ ih | exL _ ih | blockR _ ih | blockL _ ih =>
    apply ih
    try simp only [List.length_cons, List.length_append, List.length_map] at b
    simpa only [weakenTerm, weakenPredicate, List.length_cons,
      List.length_append, List.length_map] using b
  | contract _ ih | contractFact _ _ ih =>
    exact pay_right b.below.head (ih (b.cons b.below.head))
  | exPredR _ _ ih => exact pack_gain (ih b)
  | exPredL p ih =>
    cases b.casesCons with
    | inl l =>
      apply pay_left l
      apply observe_mono b.below.head
      intro v
      apply monotone p
      rw [List.length_cons, weakenPredicate, List.length_map]
      exact b.below.tail.cons (Value.refl v)
    | inr r =>
      apply pay_right b.below.head
      refine Value.trans (observe_gain (e 0) (G := fun x => eval p.shape (push x (skip 1 f))) ?_)
        (observe_mono b.below.head (fun _ => Value.refl _))
      intro v
      apply ih
      rw [List.length_cons, weakenPredicate, List.length_map]
      exact r.cons (Value.refl v)
  | cut p _ ih jh =>
    rw [List.length_append] at b
    simp only [Tree.shape, eval, p.shape_width]
    apply jh
    cases b.casesAppend with
    | inl l => exact .head b.below.rest (ih l)
    | inr r => exact r.cons (monotone p b.below.first)
  | rewrite _ p ih =>
    rw [List.length_append, List.length_map] at b
    cases b.casesAppend with
    | inl l => exact pay_left (gain_total l) (monotone p b.below.rest)
    | inr r => exact pay_right (total_mono b.below.first) (ih r)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
