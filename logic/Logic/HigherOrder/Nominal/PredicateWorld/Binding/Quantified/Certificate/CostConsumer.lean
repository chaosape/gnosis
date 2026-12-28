import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostPlace

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost.MELL
open Value
variable {S : Signature} {N : List (Ty S.arity)}
open Logic.HigherOrder.Quantified (weakeningSubstitution)

theorem Pays.right {b x y} (h : Pays b x y) (z : Value) : Pays b (pay z x) (pay z y) :=
  .intro (pay_mono (Value.refl _) h.1) (fun eq => pay_right (Value.refl _) (h.2 eq))

theorem Pays.bind {b} {f g : Value -> Value} (h : forall x, Pays b (f x) (g x)) :
    Pays b (lam f) (lam g) := by
  refine .intro (lam_mono (fun x => (h x).1)) ?_
  intro eq t ht
  cases t with
  | tick n => exact pay_right (Value.refl unit) ((h empty).2 eq) (.tick n) ht
  | call s t => exact (h (sample s)).1 _ ht
  | _ => contradiction

theorem Pays.packaged {b x y} (h : Pays b x y) : Pays b (pack x) (pack y) :=
  .intro (pack_mono h.1) (fun eq => pack_gain (h.2 eq))

theorem Pays.opened {b} {F G : Value -> Value} (v : Value) (h : forall x, Pays b (F x) (G x)) :
    Pays b (unpack v F) (unpack v G) :=
  Pays.right (.intro (observe_mono (Value.refl v) (fun x => (h x).1))
    (fun eq => observe_gain v (fun x => (h x).2 eq))) v

def Carries (p q : Skeleton) (i : Nat) := forall e,
  Pays (spends p q i) (eval (p.consume q i) e)
    (eval q (place i (eval p e) (skip p.width e)))

variable {P G} {h : History S N P G} {xs ys : Context S N P G} {a b c : Formula S N P G}

def Handles (q : Tree .full h xs c) :=
  forall {g u rest} (p : Tree .full h g u) (f : Focus u xs rest),
    p.check = true -> q.check = true -> p.hasCut = false -> q.hasCut = false ->
    Safe p.shape -> Safe q.shape -> Carries p.shape q.shape f.index

namespace Handles

theorem exchange (r : Permutation xs ys) (q : Tree .full h xs c) (ih : Handles q) :
    Handles (.exchange r q) := by
  intro g u rest p f ap aq fp fq hp hq e
  have v := ih p (r.pullback f).selected ap aq fp fq hp hq
    (route (.under g.length (r.pullback f).exchange.route) e)
  simp only [p.shape_width, underEval, skipUnder] at v
  rw [Tree.shape, spends, Skeleton.consume.eq_def]
  simp only [eval, Permutation.route_pull, p.shape_width, routePlace]
  exact v

theorem lolliR (q : Tree .full h (a :: xs) b) (ih : Handles q) : Handles (.lolliR q) := by
  intro g u rest p f ap aq fp fq hp hq e
  rw [Tree.shape, spends, Skeleton.consume.eq_def]
  simp only [eval]
  apply Pays.bind
  intro x
  have v := ih p (.tail f) ap aq fp fq hp hq (place g.length x e)
  simp only [p.shape_width, placeEval, skipPlace, Focus.index, place_next] at v
  simp only [p.shape_width, frontPlace]
  exact v

theorem promote (q : Tree .full h xs c) (ih : Handles q) : Handles (.promote q) := by
  intro g u rest p f ap aq fp fq hp hq e
  rw [Tree.shape, spends, Skeleton.consume.eq_def]
  dsimp only
  cases ht : p.shape.reusableTags with
  | some bs => exact (ih p f ap (Bool.and_eq_true_iff.mp aq).2 fp fq hp hq.2 e).right unit
  | none =>
    have v := produced p (.exchange f.front (.promote q)) (Focus.reuseDemand (flags xs)[f.index]?)
      hp fp (Nat.zero_lt_succ _) e
    simp only [Tree.shape, Focus.route_front, spend, eval, frontPlace] at v
    exact .free v.1

theorem oneL (q : Tree .full h xs c) (ih : Handles q) :
    Handles (.oneL q) := by
  intro g u rest p f ap aq fp fq hp hq
  cases f with
  | head =>
    intro e
    rw [Focus.index, place_zero, Tree.shape, Skeleton.consume.eq_def]
    exact produced p (.oneL q) _ hp fp (Nat.zero_lt_succ _) e
  | tail i =>
    apply atPlace g.length
    intro x e
    rw [Tree.shape, Focus.index, Skeleton.consume.eq_def]
    have v := ih p i ap aq fp fq hp hq
      e
    simp only [spends, eval, p.shape_width, placeEval, skipPlace, place_next,
      backPlace, push, skip_one]
    rw [p.shape_width] at v
    exact v.right x

theorem weaken (q : Tree .full h xs c) (ih : Handles q) :
    Handles (.weaken (A := a) q) := by
  intro g u rest p f ap aq fp fq hp hq
  cases f with
  | head =>
    intro e
    rw [Focus.index, place_zero, Tree.shape, Skeleton.consume.eq_def]
    exact produced p (.weaken (A := a) q) _ hp fp (Nat.zero_lt_succ _) e
  | tail i =>
    apply atPlace g.length
    intro x e
    rw [Tree.shape, Focus.index, Skeleton.consume.eq_def]
    have v := ih p i ap aq fp fq hp hq
      e
    simp only [spends, eval, p.shape_width, placeEval, skipPlace, place_next,
      backPlace, push, skip_one]
    rw [p.shape_width] at v
    exact v.right x

theorem tensorL (q : Tree .full h (a :: b :: xs) c) (ih : Handles q) :
    Handles (.tensorL q) := by
  intro g u rest p f ap aq fp fq hp hq
  cases f with
  | head =>
    intro e
    rw [Focus.index, place_zero, Tree.shape, Skeleton.consume.eq_def]
    exact produced p (.tensorL q) _ hp fp (Nat.zero_lt_succ _) e
  | tail i =>
    apply atPlace g.length
    intro x e
    rw [Tree.shape, Focus.index, Skeleton.consume.eq_def]
    have v := ih p (.tail (.tail i)) ap aq fp fq hp hq
      (place g.length (project .left x) (place g.length (project .right x) e))
    simp only [p.shape_width, placeEval, skipPlace, Focus.index, place_next] at v
    simp only [spends, eval, p.shape_width, placeEval, skipPlace, place_next,
      backPlace, push, skip_one, swapTwo]
    exact v.right x

theorem contract (q : Tree .full h (.bang a :: .bang a :: xs) c) (ih : Handles q) :
    Handles (.contract q) := by
  intro g u rest p f ap aq fp fq hp hq
  cases f with
  | head =>
    intro e
    rw [Focus.index, place_zero, Tree.shape, Skeleton.consume.eq_def]
    exact produced p (.contract q) _ hp fp (Nat.zero_lt_succ _) e
  | tail i =>
    apply atPlace g.length
    intro x e
    rw [Tree.shape, Focus.index, Skeleton.consume.eq_def]
    have v := ih p (.tail (.tail i)) ap aq fp fq hp hq
      (place g.length x (place g.length x e))
    simp only [p.shape_width, placeEval, skipPlace, Focus.index, place_next] at v
    simp only [spends, eval, p.shape_width, placeEval, skipPlace, place_next,
      backPlace, push, swapTwo]
    exact v.right x

theorem derelict (q : Tree .full h (a :: xs) c) (ih : Handles q) :
    Handles (.derelict q) := by
  intro g u rest p f ap aq fp fq hp hq
  cases f with
  | head =>
    intro e
    rw [Focus.index, place_zero, Tree.shape, Skeleton.consume.eq_def]
    exact produced p (.derelict q) _ hp fp (Nat.zero_lt_succ _) e
  | tail i =>
    apply atPlace g.length
    intro x e
    rw [Tree.shape, Focus.index, Skeleton.consume.eq_def]
    have v := ih p (.tail i) ap aq fp fq hp hq
      (place g.length x e)
    simp only [p.shape_width, placeEval, skipPlace, Focus.index, place_next] at v
    simp only [spends, eval, p.shape_width, placeEval, skipPlace, place_next,
      backPlace, frontPlace]
    exact v

theorem allL {s} {body : Formula S N P (s :: G)} (t : Term S G s)
    (q : Tree .full h (body.instantiateTerm t :: xs) c) (ih : Handles q) :
    Handles (.allL (a := body) t q) := by
  intro g u rest p f ap aq fp fq hp hq
  cases f with
  | head =>
    intro e
    rw [Focus.index, place_zero, Tree.shape, Skeleton.consume.eq_def]
    exact produced p (.allL (a := body) t q) _ hp fp (Nat.zero_lt_succ _) e
  | tail i =>
    apply atPlace g.length
    intro x e
    rw [Tree.shape, Focus.index, Skeleton.consume.eq_def]
    have v := ih p (.tail i) ap aq fp fq hp hq
      (place g.length x e)
    simp only [p.shape_width, placeEval, skipPlace, Focus.index, place_next] at v
    simp only [spends, eval, p.shape_width, placeEval, skipPlace, place_next,
      backPlace, frontPlace]
    exact v

theorem allPredL {K} {body : Formula S N (K :: P) G} (t : Formula S N P (K ++ G))
    (q : Tree .full h (body.instantiatePredicate t :: xs) c) (ih : Handles q) :
    Handles (.allPredL (a := body) t q) := by
  intro g u rest p f ap aq fp fq hp hq
  cases f with
  | head =>
    intro e
    rw [Focus.index, place_zero, Tree.shape, Skeleton.consume.eq_def]
    exact produced p (.allPredL (a := body) t q) _ hp fp (Nat.zero_lt_succ _) e
  | tail i =>
    apply atPlace g.length
    intro x e
    rw [Tree.shape, Focus.index, Skeleton.consume.eq_def]
    have v := ih p (.tail i) ap aq fp fq hp hq
      (place g.length x e)
    simp only [p.shape_width, placeEval, skipPlace, Focus.index, place_next] at v
    simp only [spends, eval, p.shape_width, placeEval, skipPlace, place_next,
      backPlace, frontPlace]
    exact v

theorem allR {s} {body : Formula S N P (s :: G)}
    (q : Tree .full (.ordinary s h) (weakenTerm s xs) body) (ih : Handles q) :
    Handles (.allR (g := xs) q) := by
  intro g u rest p f ap aq fp fq hp hq
  let lifted := p.enterOrdinary s
  have eq := Tree.shape_enterOrdinary p s ap
  have v := ih lifted.tree (f.map (Formula.substitute (weakeningSubstitution s)))
    (lifted.acceptance ap) aq (lifted.cutEq.trans fp) fq (by rw [eq]; exact hp) hq
  simp only [lifted, eq] at v
  erw [Focus.index_map] at v
  intro e
  rw [Tree.shape, Skeleton.consume.eq_def]
  exact v e

theorem allPredR {K} {body : Formula S N (K :: P) G}
    (q : Tree .full (.predicate K h) (weakenPredicate K xs) body) (ih : Handles q) :
    Handles (.allPredR (g := xs) q) := by
  intro g u rest p f ap aq fp fq hp hq
  let lifted := p.enterPredicate K
  have eq := Tree.shape_enterPredicate p K ap
  have v := ih lifted.tree (f.map (Formula.rename (fun i => .there (b := K) i)))
    (lifted.acceptance ap) aq (lifted.cutEq.trans fp) fq (by rw [eq]; exact hp) hq
  simp only [lifted, eq] at v
  erw [Focus.index_map] at v
  intro e
  rw [Tree.shape, Skeleton.consume.eq_def]
  exact v e

theorem exL {s} {body : Formula S N P (s :: G)}
    (q : Tree .full (.ordinary s h) (body :: weakenTerm s xs) (c.substitute (weakeningSubstitution s))) (ih : Handles q) :
    Handles (.exL (g := xs) (c := c) q) := by
  intro g u rest p f ap aq fp fq hp hq
  cases f with
  | head =>
    intro e
    rw [Focus.index, place_zero, Tree.shape, Skeleton.consume.eq_def]
    exact produced p (.exL (g := xs) (c := c) q) _ hp fp (Nat.zero_lt_succ _) e
  | tail f =>
    apply atPlace g.length
    intro x e
    let lifted := p.enterOrdinary s
    have eq := Tree.shape_enterOrdinary p s ap
    have v := ih lifted.tree (.tail (f.map (Formula.substitute (weakeningSubstitution s))))
      (lifted.acceptance ap) aq (lifted.cutEq.trans fp) fq (by rw [eq]; exact hp) hq (place g.length x e)
    simp only [lifted, eq, Focus.index, p.shape_width, placeEval, skipPlace, place_next] at v
    erw [Focus.index_map] at v
    rw [Tree.shape, Focus.index, Skeleton.consume.eq_def]
    simp only [spends, eval, p.shape_width, placeEval, skipPlace, place_next, backPlace, frontPlace]
    exact v

theorem exPredL {K} {body : Formula S N (K :: P) G}
    (q : Tree .full (.predicate K h) (body :: weakenPredicate K xs) (c.rename (fun i => .there i)))
    (ih : Handles q) : Handles (.exPredL (g := xs) (c := c) q) := by
  intro g u rest p f ap aq fp fq hp hq
  cases f with
  | head =>
    intro e
    rw [Focus.index, place_zero, Tree.shape, Skeleton.consume.eq_def]
    exact produced p (.exPredL (g := xs) (c := c) q) _ hp fp (Nat.zero_lt_succ _) e
  | tail f =>
    apply atPlace g.length
    intro x e
    rw [Tree.shape, Focus.index, Skeleton.consume.eq_def]
    simp only [spends, eval, p.shape_width, placeEval, skipPlace, place_next,
      backPlace, frontPlace, push, skip_one]
    apply Pays.opened
    intro y
    let lifted := p.enterPredicate K
    have eq := Tree.shape_enterPredicate p K ap
    have v := ih lifted.tree (.tail (f.map (Formula.rename (fun i => .there (b := K) i))))
      (lifted.acceptance ap) aq (lifted.cutEq.trans fp) fq (by rw [eq]; exact hp) hq (place g.length y e)
    simp only [lifted, eq, Focus.index, p.shape_width, placeEval, skipPlace, place_next] at v
    erw [Focus.index_map] at v
    exact v

end Handles
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost.MELL
