import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostConsumer

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost.MELL
open Value
variable {S : Signature} {N : List (Ty S.arity)}
variable {P G} {h : History S N P G} {xs ys : Context S N P G} {a b c : Formula S N P G}

theorem Pays.pairL {b x y} (a : Pays b x y) (z) : Pays b (pair x z) (pair y z) := by
  refine .intro (pair_mono a.1 (Value.refl _)) ?_
  intro h t ht
  cases t with
  | tick n => exact pay_left (a.2 h) (Value.refl z) (.tick n) ht
  | _ => exact pair_mono a.1 (Value.refl z) _ ht

theorem Pays.pairR {b x y} (a : Pays b x y) (z) : Pays b (pair z x) (pair z y) := by
  refine .intro (pair_mono (Value.refl _) a.1) ?_
  intro h t ht
  cases t with
  | tick n => exact pay_right (Value.refl z) (a.2 h) (.tick n) ht
  | _ => exact pair_mono (Value.refl z) a.1 _ ht

private theorem skipEarly {i m} (lt : i < m) (x e) :
    skip m (place i x e) = skip (m-1) e := by
  funext j; simp only [skip, place]; grind

private theorem skipLate (n i x e) :
    skip n (place (n+i) x e) = place i x (skip n e) := by
  funext j; simp only [skip, place]; grind

theorem splitWidth {g u rest} (p : Tree .full h g u) (q : Tree .full h xs a)
    (f : Focus u xs rest) (ap : p.check = true) (aq : q.check = true)
    (fp : p.hasCut = false) (fq : q.hasCut = false) :
    (p.shape.consume q.shape f.index).width = g.length + (xs.length-1) := by
  rw [<- Tree.shape_consumerCut p q f ap aq fp fq, Tree.shape_width, List.length_append,
    f.length, Nat.add_sub_cancel]

private theorem leftEval (q : Tree .full h xs a) (n i x e) :
    eval q.shape (route (.swapBlocks xs.length n) e) =
    eval q.shape (place (xs.length+i) x (skip n e)) := by
  apply localEval
  intro j lt
  rw [route_swap, ite_eq_left lt, place, ite_eq_left (by omega), skip, Nat.add_comm]

private theorem rightEval (p : Tree .full h xs a) (m e) :
    eval p.shape (skip m (route (.swapBlocks m xs.length) e)) = eval p.shape e := by
  apply localEval
  intro j lt
  rw [skip, route_swap]; grind

private theorem rightSkip (m n e) :
    skip n (skip m (route (.swapBlocks m n) e)) = skip m (skip n e) := by
  funext i
  simp only [skip, route_swap]; grind

theorem Handles.tensorR (q : Tree .full h xs a) (r : Tree .full h ys b)
    (l : Handles q) (t : Handles r) : Handles (.tensorR q r) := by
  intro g u rest p f ap aq fp fq hp hq e
  simp only [Tree.check, Bool.and_eq_true] at aq
  simp only [Tree.hasCut, Bool.or_eq_false_iff] at fq
  have key := f.split_index xs ys
  generalize f.split xs ys = side at key
  rw [Tree.shape, Skeleton.consume.eq_def, spends]
  cases side with
  | left i =>
    change i.index = f.index at key
    have w := splitWidth p q i ap aq.1 fp fq.1
    have v := l p i ap aq.1 fp fq.1 hp hq.1 e
    simp only [p.shape_width] at v
    simp only [<- key, q.shape_width, i.index_lt, ite_true, eval, w, p.shape_width,
      skipEarly i.index_lt, skip_skip]
    exact v.pairL _
  | right i =>
    change xs.length + i.index = f.index at key
    have v := t p i ap aq.2 fp fq.2 hp hq.2 (skip xs.length (route (.swapBlocks xs.length g.length) e))
    simp only [p.shape_width, rightEval, rightSkip] at v
    simp only [<- key, q.shape_width, Nat.not_lt_of_ge (Nat.le_add_right _ _), ite_false,
      Nat.add_sub_cancel_left, eval, p.shape_width, skipLate]
    rw [leftEval q g.length i.index (eval p.shape e)]
    exact v.pairR _

private theorem argEval (q : Tree .full h xs a) (n i x e) :
    eval q.shape (skip 1 (route (.swapBlocks (xs.length+1) n) e)) =
      eval q.shape (place (xs.length+i) x (skip 1 (skip n e))) := by
  apply localEval
  intro j lt
  rw [skip, route_swap, ite_eq_left (by omega), place, ite_eq_left (by omega)]
  simp only [skip]; congr 1; omega

private theorem argument (r : Tree .full h (b :: ys) c) {x y flag}
    (v : Pays flag x y) (f : Value) (e) :
    Pays flag (pay x (eval r.shape (push (app f x) e)))
      (pay y (eval r.shape (push (app f y) e))) := by
  have m := monotone r (Below.cons (n := ys.length) (e := e) (f := e) (fun _ _ => Value.refl _)
    (app_mono (Value.refl f) v.1))
  exact .intro (pay_mono v.1 m) (fun h => pay_left (v.2 h) m)

theorem Handles.lolliL (q : Tree .full h xs a) (r : Tree .full h (b :: ys) c)
    (l : Handles q) (t : Handles r) : Handles (.lolliL q r) := by
  intro g u rest p f ap aq fp fq hp hq
  cases f with
  | head =>
    intro e
    rw [Focus.index, place_zero, Tree.shape, Skeleton.consume.eq_def]
    exact produced p (.lolliL q r) _ hp fp (Nat.zero_lt_succ _) e
  | tail f =>
    simp only [Tree.check, Bool.and_eq_true] at aq
    simp only [Tree.hasCut, Bool.or_eq_false_iff] at fq
    have key := f.split_index xs ys
    generalize f.split xs ys = side at key
    cases side with
    | left i =>
      apply atPlace g.length
      intro x e
      change i.index = f.index at key
      have w := splitWidth p q i ap aq.1 fp fq.1
      have v := l p i ap aq.1 fp fq.1 hp hq.1 e
      simp only [p.shape_width] at v
      rw [Tree.shape, Focus.index, Skeleton.consume.eq_def, spends]
      simp only [<- key, q.shape_width, i.index_lt, ite_true, eval, w, p.shape_width,
        backPlace, push, skip_push, placeEval, skipPlace, place_next,
        skipEarly i.index_lt, skip_skip]
      exact (argument r v _ _).right _
    | right i =>
      intro e
      change xs.length + i.index = f.index at key
      let E := route (.swapBlocks (xs.length+1) g.length) e
      let y := app (e g.length) (eval q.shape (skip 1 E))
      have v := t p (.tail i) ap aq.2 fp fq.2 hp hq.2 (place g.length y (skip (xs.length+1) E))
      simp only [Focus.index, p.shape_width, placeEval, skipPlace, place_next, E, y, rightEval,
        rightSkip] at v
      rw [Tree.shape, Focus.index, Skeleton.consume.eq_def, spends]
      have hd : E 0 = e g.length := by simp [E, route_swap]
      have eq (v : Value) (d : Env) : place (xs.length+i.index+1) v d =
          push (d 0) (place (xs.length+i.index) v (skip 1 d)) := by
        rw [<- place_next]; congr 1; funext j; cases j <;> rfl
      simp only [<- key, q.shape_width, Nat.not_lt_of_ge (Nat.le_add_right _ _), ite_false,
        Nat.add_sub_cancel_left, eval, p.shape_width, frontPlace, eq, push, skip_push,
        skipLate]
      unfold E at hd
      have sz (d : Env) : skip 0 d = d := rfl
      have head : skip g.length e 0 = e g.length := by simp [skip]
      rw [hd, head, sz, <- argEval q g.length i.index (eval p.shape e) e]
      simp only [skip_skip, Nat.add_assoc, Nat.add_comm 1] at v |-
      exact (v.right _).right _


theorem handles (q : Tree .full h xs c) (hq : Safe q.shape) : Handles q := by
  induction q with
  | id =>
    intro g u rest p f _ _ _ _ _ _ e
    cases f
    case tail f => cases f
    rw [Tree.shape, Focus.index, Skeleton.consume.eq_def, place_zero]
    simp only [spends, show spend p.shape .id = false by cases p.shape <;> rfl]
    exact Pays.free (Value.refl _)
  | oneR => intro _ _ _ _ f; cases f
  | cut => intro _ _ _ _ _ _ _ _ fq; cases fq
  | exchange r q ih => exact Handles.exchange r q (ih hq)
  | oneL q ih => exact Handles.oneL q (ih hq)
  | tensorL q ih => exact Handles.tensorL q (ih hq)
  | tensorR q r ih jh => exact Handles.tensorR q r (ih hq.1) (jh hq.2)
  | lolliR q ih => exact Handles.lolliR q (ih hq)
  | lolliL q r ih jh => exact Handles.lolliL q r (ih hq.1) (jh hq.2)
  | promote q ih => exact Handles.promote q (ih hq.2)
  | derelict q ih => exact Handles.derelict q (ih hq)
  | weaken q ih => exact Handles.weaken q (ih hq)
  | contract q ih => exact Handles.contract q (ih hq)
  | allR q ih => exact Handles.allR q (ih hq)
  | allL t q ih => exact Handles.allL t q (ih hq)
  | allPredR q ih => exact Handles.allPredR q (ih hq)
  | allPredL t q ih => exact Handles.allPredL t q (ih hq)
  | exL q ih => exact Handles.exL q (ih hq)
  | exPredL q ih => exact Handles.exPredL q (ih hq)
  | exPredR _ q ih =>
    intro g u rest p f ap aq fp fq hp hq' e
    rw [Tree.shape, Skeleton.consume.eq_def]
    exact (ih hq p f ap aq fp fq hp hq' e).packaged
  | exR _ q ih =>
    intro g u rest p f ap aq fp fq hp hq' e
    rw [Tree.shape, Skeleton.consume.eq_def]
    exact ih hq p f ap aq fp fq hp hq' e
  | _ => exact False.elim hq


end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost.MELL
