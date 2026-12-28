import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostSplit

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost.MELL
open Value
variable {S : Signature} {N : List (Ty S.arity)}
variable {P G} {h : History S N P G} {xs ys : Context S N P G} {a b c : Formula S N P G}

/-- A sweep either spends a charge at every environment or reduces the
    structural measure without increasing any observation. -/
def Progress (p : Skeleton) :=
  Safe p.sweep /\ Exists fun b =>
    (forall e, Pays b (eval p.sweep e) (eval p e)) /\
    (b = false -> p.active = true -> Less p.sweep p)

private theorem idle {p : Skeleton} (s : Safe p) (a : p.active = false) : Progress p := by
  rw [Progress, Skeleton.sweep_inactive a]
  exact .intro s (.intro false (.intro (fun _ => .free (Value.refl _)) (by simp [a])))

private theorem narrow {x y : Skeleton} (h : Less x y) (z : Skeleton) :
    Less (.cut x z) (.cut y z) /\ Less (.cut z x) (.cut z y) := by
  simp only [Less, weight, routes] at *
  cases h with
  | inl lt =>
    have pos : 0 < weight z + 4 := by omega
    exact .intro (.inl (Nat.mul_lt_mul_of_pos_right (by omega) pos))
      (.inl (Nat.mul_lt_mul_of_pos_left (by omega) pos))
  | inr eq => rw [eq.1]; omega

private theorem atCut (p : Tree .full h xs a) (q : Tree .full h (a :: ys) c)
    (ap : p.check = true) (aq : q.check = true) (hp : Safe p.shape) (hq : Safe q.shape)
    (ih : Progress p.shape) (jh : Progress q.shape) : Progress (.cut p.shape q.shape) := by
  let .intro sp (.intro b ih) := ih
  let .intro sq (.intro d jh) := jh
  have width : p.shape.sweep.width = p.shape.width := by
    rw [<- p.shape_sweep ap, Tree.shape_width, Tree.shape_width]
  cases l : p.shape.active with
  | true =>
    simp only [Progress, Skeleton.sweep, l, ite_true, Skeleton.active, true_implies]
    refine .intro (.intro sp hq) (.intro b (.intro ?_ (fun eq => (narrow (ih.2 eq l) _).1)))
    intro e
    simp only [eval, width]
    have t : Below ys.length (skip p.shape.width e) (skip p.shape.width e) :=
      fun _ _ => Value.refl _
    exact .intro (monotone q (t.cons (ih.1 e).1)) (fun eq => gain q (.head t ((ih.1 e).2 eq)))
  | false =>
    cases r : q.shape.active with
    | true =>
      simp only [Progress, Skeleton.sweep, l, r, Bool.false_eq_true, ite_false, ite_true,
        Skeleton.active, true_implies]
      exact .intro (.intro hp sq) (.intro d
        (.intro (fun _ => jh.1 _) (fun eq => (narrow (jh.2 eq r) _).2)))
    | false =>
      have fp := p.shape_active.symm.trans l
      have fq := q.shape_active.symm.trans r
      have ready := typedReady p q .head aq fq hq
      have hnum := routed p.shape q.shape 0 hp hq l
      have hsem := handles q hq p .head ap aq fp fq hp hq
      rw [Progress, Skeleton.cut_sweep_free l r, Skeleton.interact.eq_def]
      split
      next eq =>
        refine .intro hq (.intro false (.intro ?_ ?_))
        . intro e
          have he : push (e 0) (skip 1 e) = e := by funext i; cases i <;> rfl
          simp only [eq, eval, Skeleton.width, he]
          exact .free (Value.refl _)
        . intro _ _
          left
          simp only [eq, weight, Nat.mul_add, Nat.add_mul]; omega
      next =>
        refine .intro hnum.1 (.intro (spends p.shape q.shape 0) (.intro ?_ (fun eq _ => (hnum.2 eq).2 ready)))
        intro e
        have v := hsem e
        rw [Focus.index, place_zero] at v
        exact v

private theorem double {s t : Skeleton} (l : s.active = true -> Less s.sweep s)
    (r : t.active = true -> Less t.sweep t) (a : (s.active || t.active) = true) :
    Less (.tensorR s.sweep t.sweep) (.tensorR s t) := by
  have lc : Less s.sweep s \/ s.sweep = s := by
    cases h : s.active with
    | true => exact .inl (l h)
    | false => exact .inr (Skeleton.sweep_inactive h)
  have rc : Less t.sweep t \/ t.sweep = t := by
    cases h : t.active with
    | true => exact .inl (r h)
    | false => exact .inr (Skeleton.sweep_inactive h)
  simp only [Less, weight, routes, Bool.or_eq_true] at *
  have l1 : weight s.sweep <= weight s := by grind
  have r1 : weight t.sweep <= weight t := by grind
  by_cases ls : weight s.sweep < weight s
  . left
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right ls 10)
      (by omega)) (Nat.mul_le_mul_left _ (Nat.add_le_add_right r1 10))
  by_cases rs : weight t.sweep < weight t
  . left
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right l1 10))
      (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right rs 10) (by omega))
  right
  exact .intro (by rw [show weight s.sweep = weight s by omega,
    show weight t.sweep = weight t by omega]) (by grind)

private theorem pairBoth {x y u v : Value} {b d}
    (l : Pays b x y) (r : Pays d u v) : Pays (b || d) (pair x u) (pair y v) := by
  refine .intro (pair_mono l.1 r.1) ?_
  intro h
  cases Bool.or_eq_true_iff.mp h with
  | inl a => exact Value.trans ((l.pairL _).2 a) (pair_mono (Value.refl _) r.1)
  | inr a => exact Value.trans ((r.pairR _).2 a) (pair_mono l.1 (Value.refl _))

private theorem applyBoth (q : Tree .full h (b :: ys) c) {x y : Value}
    {f : Value} {e : Env} {i j}
    (l : Pays i x y) (r : forall g, Pays j (eval q.shape.sweep g) (eval q.shape g)) :
    Pays (i || j) (pay x (eval q.shape.sweep (push (app f x) e)))
      (pay y (eval q.shape (push (app f y) e))) := by
  have m := monotone q (Below.cons (n := ys.length) (e := e) (f := e) (fun _ _ => Value.refl _)
    (app_mono (Value.refl f) l.1))
  have a := r (push (app f x) e)
  refine .intro (pay_mono l.1 (Value.trans a.1 m)) ?_
  intro h
  cases Bool.or_eq_true_iff.mp h with
  | inl hi => exact pay_left (l.2 hi) (Value.trans a.1 m)
  | inr hj => exact pay_right l.1 (Value.trans (a.2 hj) m)

theorem progress (p : Tree .full h xs c) (ap : p.check = true) (hp : Safe p.shape) :
    Progress p.shape := by
  induction p with
  | id | oneR => exact idle hp rfl
  | cut p q ih jh =>
    let .intro l r := Bool.and_eq_true_iff.mp ap
    exact atCut p q l r hp.1 hp.2 (ih l hp.1) (jh r hp.2)
  | tensorR p q ih jh | lolliL p q ih jh =>
    let .intro l r := Bool.and_eq_true_iff.mp ap
    let .intro sp (.intro i (.intro u du)) := ih l hp.1
    let .intro sq (.intro j (.intro v dv)) := jh r hp.2
    have eq : p.shape.sweep.width = p.shape.width := by
      rw [<- p.shape_sweep l, Tree.shape_width, Tree.shape_width]
    refine .intro (.intro sp sq) (.intro (i || j) (.intro ?_ ?_))
    . intro e
      simp only [Tree.shape, Skeleton.sweep, eval, eq]
      first | exact pairBoth (u _) (v _) | exact (applyBoth q (u _) v).right _
    . intro h a
      let .intro li rj := Bool.or_eq_false_iff.mp h
      exact double (du li) (dv rj) a
  | promote _ ih =>
    let .intro s (.intro i (.intro u du)) := ih (Bool.and_eq_true_iff.mp ap).2 hp.2
    refine .intro (.intro hp.1 s) (.intro i (.intro (fun _ => (u _).right unit) ?_))
    simp only [Tree.shape, Skeleton.sweep, Skeleton.active, Less, weight, routes] at *
    grind only
  | exchange _ _ ih | oneL _ ih | tensorL _ ih | lolliR _ ih
  | derelict _ ih | weaken _ ih | contract _ ih | allR _ ih | allL _ _ ih
  | exPredR _ _ ih | exPredL _ ih | exR _ _ ih | exL _ ih | allPredR _ ih | allPredL _ _ ih =>
    let .intro s (.intro i (.intro u du)) := ih ap hp
    refine .intro s (.intro i (.intro ?_ ?_))
    . intro e
      simp only [Tree.shape, Skeleton.sweep, eval]
      first
      | exact u _
      | exact (u _).right _
      | exact Pays.bind (fun _ => u _)
      | exact (u _).packaged
      | exact Pays.opened _ (fun _ => u _)
    . simp only [Tree.shape, Skeleton.sweep, Skeleton.active, Less, weight, routes] at *
      grind only
  | _ => exact False.elim hp

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost.MELL
