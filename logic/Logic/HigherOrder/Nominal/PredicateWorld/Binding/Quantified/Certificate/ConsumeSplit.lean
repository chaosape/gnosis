import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RoutingStep

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

variable {P G} {h : History S N P G} {xs ys : Context S N P G} {a b c : Formula S N P G}

/-- Strong induction hypothesis for consumer routing. Both inputs are
    accepted and in normal form when the runner reaches this operation. -/
def Routes (q : Tree .full h xs c) : Prop :=
  forall {g a rest} (p : Tree .full h g a) (f : Focus a xs rest),
    p.check = true -> q.check = true -> p.hasCut = false -> q.hasCut = false ->
    (p.consumerCut q f).tree.shape = Skeleton.consume p.shape q.shape f.index

theorem Routes.tensorR (q : Tree .full h xs a) (r : Tree .full h ys b)
    (left : Routes q) (right : Routes r) : Routes (.tensorR q r) := by
  intro g u rest p f hp hq fp fq
  simp only [Tree.check, Bool.and_eq_true] at hq
  simp only [Tree.hasCut, Bool.or_eq_false_iff] at fq
  have key := f.split_index xs ys
  change (p.routeTensor q r (fun i => p.consumerCut q i)
    (fun i => p.consumerCut r i) (f.split xs ys)).tree.shape = _
  generalize f.split xs ys = side at key |-
  cases side with
  | left i =>
    change i.index = f.index at key
    simp only [Tree.routeTensor.eq_def, ReductionResult.shape_cast, Tree.shape, left p i hp hq.1 fp fq.1]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Tree.shape_width, <- key, i.index_lt, ite_true]
  | right i =>
    change xs.length + i.index = f.index at key
    simp only [Tree.routeTensor.eq_def, Tree.shape, right p i hp hq.2 fp fq.2, Permutation.route_swapPrefix]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Tree.shape_width, <- key, Nat.add_sub_cancel_left, Nat.not_lt_of_ge (Nat.le_add_right _ _),
      ite_false]

theorem Routes.lolliL (q : Tree .full h xs a) (r : Tree .full h (b :: ys) c)
    (left : Routes q) (right : Routes r) : Routes (.lolliL q r) := by
  intro g u rest p f hp hq fp fq
  cases f with
  | head => exact Tree.shape_producerCut p (.lolliL q r) hp hq fp (.lolliL q r)
  | tail f =>
    simp only [Tree.check, Bool.and_eq_true] at hq
    simp only [Tree.hasCut, Bool.or_eq_false_iff] at fq
    have key := f.split_index xs ys
    change (p.routeLolli q r (fun i => p.consumerCut q i)
      (fun i => p.consumerCut r (.tail i)) (f.split xs ys)).tree.shape = _
    generalize f.split xs ys = side at key |-
    cases side with
    | left i =>
      change i.index = f.index at key
      simp only [Tree.routeLolli.eq_def, ReductionResult.exchange, ReductionResult.shape_cast, Tree.shape, left p i hp hq.1 fp fq.1,
        Permutation.route_reverse, Permutation.route_pullFront, Focus.index]
      conv => rhs; rw [Skeleton.consume.eq_def]
      simp only [Tree.shape_width, <- key, i.index_lt, ite_true]
    | right i =>
      change xs.length + i.index = f.index at key
      simp only [Tree.routeLolli.eq_def, Tree.shape, right p (.tail i) hp hq.2 fp fq.2, Permutation.route_swapPrefix,
        ReductionResult.exchange, Permutation.route_pullFront, List.length_cons, Focus.index]
      conv => rhs; rw [Skeleton.consume.eq_def]
      simp only [Tree.shape_width, <- key, Nat.add_sub_cancel_left, Nat.not_lt_of_ge (Nat.le_add_right _ _),
        ite_false]

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
