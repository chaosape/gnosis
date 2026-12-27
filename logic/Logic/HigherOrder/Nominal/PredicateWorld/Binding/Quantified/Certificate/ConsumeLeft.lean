import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ConsumePrefix
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ConsumePromotion

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

open Logic.HigherOrder.Quantified (weakeningSubstitution)
variable {P G} {h : History S N P G} {xs ys : Context S N P G} {a b c : Formula S N P G}

theorem Skeleton.binary {p p' q q' : Skeleton} (op : Skeleton -> Skeleton -> Skeleton)
    (left : p = p') (right : q = q') : op p q = op p' q' := by rw [left, right]

private theorem back {g rest : Context S N P G} {z : Formula S N P G} {p q : Skeleton}
    (eq : p = q) :
    Skeleton.exchange (Permutation.pullFront z g rest).reverse.route p =
      Skeleton.exchange (.reverse (.front g.length)) q := by
  rw [Permutation.route_reverse, Permutation.route_pullFront, eq]

private theorem front {g rest : Context S N P G} {z : Formula S N P G} {p q : Skeleton}
    (eq : p = q) :
    Skeleton.exchange (Permutation.pullFront z g rest).route p =
      Skeleton.exchange (.front g.length) q := by
  rw [Permutation.route_pullFront, eq]

private theorem pair {g rest : Context S N P G} {z w : Formula S N P G} {p q : Skeleton}
    (eq : p = q) :
    Skeleton.exchange (Permutation.swapPrefix g [z, w] rest).route p =
      Skeleton.exchange (.swapBlocks g.length 2) q := by
  rw [Permutation.route_swapPrefix, eq]
  rfl

theorem Routes.exchange (r : Permutation xs ys) (q : Tree .full h xs c) (ih : Routes q) :
    Routes (.exchange r q) := by
  intro g a rest p f hp hq fp fq
  change Skeleton.exchange ((r.pullback f).exchange.appendLeft g).route
    (p.consumerCut q (r.pullback f).selected).tree.shape = _
  rw [Permutation.route_left, ih p _ hp hq fp fq, Tree.shape]
  conv => rhs; rw [Skeleton.consume.eq_def]
  simp only [Tree.shape_width, Permutation.route_pull]

theorem Routes.topR : Routes (Tree.topR (m := .full) (g := h) (Gamma := xs)) := by
  intro g a rest p f _ _ _ _
  change Skeleton.topR (g ++ rest).length = _
  rw [Tree.shape, Skeleton.consume.eq_def]
  simp only [List.length_append, Tree.shape_width, f.length, Nat.add_sub_cancel]

theorem Routes.zeroL : Routes (Tree.zeroL (m := .full) (g := h) (Gamma := xs) (C := c)) := by
  intro g a rest p f hp hq fp fq
  cases f with
  | head => exact Tree.shape_producerCut p .zeroL hp hq fp .zeroL
  | @tail _ _ rem i =>
    rw [Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Focus.index, Tree.shape_width, i.length, Nat.add_sub_cancel]
    refine back ?_
    exact congrArg Skeleton.zeroL (List.length_append (as := g) (bs := rem))

theorem Routes.lolliR (q : Tree .full h (a :: xs) b) (ih : Routes q) :
    Routes (.lolliR q) := by
  intro g u rest p f hp hq fp fq
  rw [Tree.shape]
  conv => rhs; rw [Skeleton.consume.eq_def]
  simp only [Tree.shape_width]
  exact congrArg Skeleton.lolliR (front (ih p (.tail f) hp hq fp fq))

theorem Routes.oneL (q : Tree .full h xs c) (ih : Routes q) :
    Routes (.oneL q) := by
  intro g u rest p f hp hq fp fq
  cases f with
  | head => exact p.shape_producerCut (.oneL q) hp hq fp (.oneL q)
  | tail i =>
    rw [Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Focus.index, Tree.shape_width]
    refine back (congrArg Skeleton.oneL ?_)
    exact ih p i hp hq fp fq

theorem Routes.tensorL (q : Tree .full h (a :: b :: xs) c) (ih : Routes q) :
    Routes (.tensorL q) := by
  intro g u rest p f hp hq fp fq
  cases f with
  | head => exact p.shape_producerCut (.tensorL q) hp hq fp (.tensorL q)
  | tail i =>
    rw [Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Focus.index, Tree.shape_width]
    refine back (congrArg Skeleton.tensorL (pair ?_))
    exact ih p (.tail (.tail i)) hp hq fp fq

theorem Routes.withL1 (q : Tree .full h (a :: xs) c) (ih : Routes q) :
    Routes (.withL1 (B := b) q) := by
  intro g u rest p f hp hq fp fq
  cases f with
  | head => exact p.shape_producerCut (.withL1 (B := b) q) hp hq fp (.withL1 q)
  | tail i =>
    rw [Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Focus.index, Tree.shape_width]
    refine back (congrArg Skeleton.withL1 (front ?_))
    exact ih p (.tail i) hp hq fp fq

theorem Routes.withL2 (q : Tree .full h (b :: xs) c) (ih : Routes q) :
    Routes (.withL2 (A := a) q) := by
  intro g u rest p f hp hq fp fq
  cases f with
  | head => exact p.shape_producerCut (.withL2 (A := a) q) hp hq fp (.withL2 q)
  | tail i =>
    rw [Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Focus.index, Tree.shape_width]
    refine back (congrArg Skeleton.withL2 (front ?_))
    exact ih p (.tail i) hp hq fp fq

theorem Routes.derelict (q : Tree .full h (a :: xs) c) (ih : Routes q) :
    Routes (.derelict q) := by
  intro g u rest p f hp hq fp fq
  cases f with
  | head => exact p.shape_producerCut (.derelict q) hp hq fp (.derelict q)
  | tail i =>
    rw [Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Focus.index, Tree.shape_width]
    refine back (congrArg Skeleton.derelict (front ?_))
    exact ih p (.tail i) hp hq fp fq

theorem Routes.weaken (q : Tree .full h xs c) (ih : Routes q) :
    Routes (.weaken (A := a) q) := by
  intro g u rest p f hp hq fp fq
  cases f with
  | head => exact p.shape_producerCut (.weaken (A := a) q) hp hq fp (.weaken q)
  | tail i =>
    rw [Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Focus.index, Tree.shape_width]
    refine back (congrArg Skeleton.weaken ?_)
    exact ih p i hp hq fp fq

theorem Routes.contract (q : Tree .full h (.bang a :: .bang a :: xs) c) (ih : Routes q) :
    Routes (.contract q) := by
  intro g u rest p f hp hq fp fq
  cases f with
  | head => exact p.shape_producerCut (.contract q) hp hq fp (.contract q)
  | tail i =>
    rw [Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Focus.index, Tree.shape_width]
    refine back (congrArg Skeleton.contract (pair ?_))
    exact ih p (.tail (.tail i)) hp hq fp fq

theorem Routes.factL (v : Equational.Fact S N G) (q : Tree .full h xs c) (ih : Routes q) :
    Routes (.factL v q) := by
  intro g u rest p f hp hq fp fq
  cases f with
  | head => exact p.shape_pureCut (fs := [v]) (.drop q) .head rfl hp hq fp
  | tail i =>
    rw [Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Focus.index, Tree.shape_width]
    refine back (congrArg Skeleton.factL ?_)
    exact ih p i hp hq fp fq

theorem Routes.contractFact (v : Equational.Fact S N G)
    (q : Tree .full h (.fact v :: .fact v :: xs) c) (ih : Routes q) :
    Routes (.contractFact v q) := by
  intro g u rest p f hp hq fp fq
  cases f with
  | head => exact p.shape_pureContractCut q rfl hp hq fp
  | tail i =>
    rw [Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Focus.index, Tree.shape_width]
    refine back (congrArg Skeleton.contractFact (pair ?_))
    exact ih p (.tail (.tail i)) hp hq fp fq

theorem Routes.allL {s} {body : Formula S N P (s :: G)} (v : Term S G s)
    (q : Tree .full h (body.instantiateTerm v :: xs) c) (ih : Routes q) :
    Routes (.allL (a := body) v q) := by
  intro g u rest p f hp hq fp fq
  cases f with
  | head => exact p.shape_producerCut (.allL (a := body) v q) hp hq fp (.allL v q)
  | tail i =>
    rw [Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Focus.index, Tree.shape_width]
    refine back (congrArg Skeleton.allL (front ?_))
    exact ih p (.tail i) hp hq fp fq

theorem Routes.allPredL {K} {body : Formula S N (K :: P) G} (v : Formula S N P (K ++ G))
    (q : Tree .full h (body.instantiatePredicate v :: xs) c) (ih : Routes q) :
    Routes (.allPredL (a := body) v q) := by
  intro g u rest p f hp hq fp fq
  cases f with
  | head => exact p.shape_producerCut (.allPredL (a := body) v q) hp hq fp (.allPredL v q)
  | tail i =>
    rw [Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Focus.index, Tree.shape_width]
    refine back (congrArg Skeleton.allPredL (front ?_))
    exact ih p (.tail i) hp hq fp fq

theorem Routes.plusL (q : Tree .full h (a :: xs) c) (r : Tree .full h (b :: xs) c)
    (left : Routes q) (right : Routes r) : Routes (.plusL q r) := by
  intro g u rest p f hp hq fp fq
  cases f with
  | head => exact p.shape_producerCut (.plusL q r) hp hq fp (.plusL q r)
  | tail i =>
    simp only [Tree.check, Bool.and_eq_true] at hq
    simp only [Tree.hasCut, Bool.or_eq_false_iff] at fq
    rw [Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Focus.index, Tree.shape_width]
    refine back (Skeleton.binary Skeleton.plusL (front ?_) (front ?_))
    . exact left p (.tail i) hp hq.1 fp fq.1
    . exact right p (.tail i) hp hq.2 fp fq.2


theorem Routes.allR {s} {body : Formula S N P (s :: G)}
    (q : Tree .full (.ordinary s h) (weakenTerm s xs) body)
    (ih : Routes q) : Routes (.allR (g := xs) q) := by
  intro g u rest p f hp hq fp fq
  let lifted := p.enterOrdinary s
  have step := ih lifted.tree (f.map (Formula.substitute (weakeningSubstitution s)))
    (lifted.acceptance hp) hq (lifted.cutEq.trans fp) fq
  simp only [lifted, Tree.shape_enterOrdinary p s hp] at step
  erw [Focus.index_map] at step
  rw [Tree.shape]
  conv => rhs; rw [Skeleton.consume.eq_def]
  refine congrArg Skeleton.allR ?_
  exact (ReductionResult.shape_cast _ _).trans step

theorem Routes.exL {s} {body : Formula S N P (s :: G)}
    (q : Tree .full (.ordinary s h) (body :: weakenTerm s xs) (c.substitute (weakeningSubstitution s)))
    (ih : Routes q) : Routes (.exL (g := xs) (c := c) q) := by
  intro g u rest p f hp hq fp fq
  cases f with
  | head => exact p.shape_producerCut (.exL (g := xs) (c := c) q) hp hq fp (.exL q)
  | tail i =>
    let lifted := p.enterOrdinary s
    have step := ih lifted.tree (.tail (i.map (Formula.substitute (weakeningSubstitution s))))
      (lifted.acceptance hp) hq (lifted.cutEq.trans fp) fq
    simp only [lifted, Tree.shape_enterOrdinary p s hp, Focus.index] at step
    erw [Focus.index_map] at step
    rw [Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Focus.index, Tree.shape_width]
    refine back (congrArg Skeleton.exL ?_)
    refine (ReductionResult.shape_cast _ _).trans ?_
    refine (ReductionResult.shape_exchange _ _).trans ?_
    rw [Permutation.route_pullFront]
    simp only [weakenTerm, List.length_map]
    exact congrArg _ step

theorem Routes.allPredR {K} {body : Formula S N (K :: P) G}
    (q : Tree .full (.predicate K h) (weakenPredicate K xs) body)
    (ih : Routes q) : Routes (.allPredR (g := xs) q) := by
  intro g u rest p f hp hq fp fq
  let lifted := p.enterPredicate K
  have step := ih lifted.tree (f.map (Formula.rename (fun i => .there (b := K) i)))
    (lifted.acceptance hp) hq (lifted.cutEq.trans fp) fq
  simp only [lifted, Tree.shape_enterPredicate p K hp] at step
  erw [Focus.index_map] at step
  rw [Tree.shape]
  conv => rhs; rw [Skeleton.consume.eq_def]
  refine congrArg Skeleton.allPredR ?_
  exact (ReductionResult.shape_cast _ _).trans step

theorem Routes.exPredL {K} {body : Formula S N (K :: P) G}
    (q : Tree .full (.predicate K h) (body :: weakenPredicate K xs) (c.rename (fun i => .there i)))
    (ih : Routes q) : Routes (.exPredL (g := xs) (c := c) q) := by
  intro g u rest p f hp hq fp fq
  cases f with
  | head => exact p.shape_producerCut (.exPredL (g := xs) (c := c) q) hp hq fp (.exPredL q)
  | tail i =>
    let lifted := p.enterPredicate K
    have step := ih lifted.tree (.tail (i.map (Formula.rename (fun i => .there (b := K) i))))
      (lifted.acceptance hp) hq (lifted.cutEq.trans fp) fq
    simp only [lifted, Tree.shape_enterPredicate p K hp, Focus.index] at step
    erw [Focus.index_map] at step
    rw [Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Focus.index, Tree.shape_width]
    refine back (congrArg Skeleton.exPredL ?_)
    refine (ReductionResult.shape_cast _ _).trans ?_
    refine (ReductionResult.shape_exchange _ _).trans ?_
    rw [Permutation.route_pullFront]
    simp only [weakenPredicate, List.length_map]
    exact congrArg _ step

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
