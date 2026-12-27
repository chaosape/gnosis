import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ConsumeSplit

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

open Logic.HigherOrder.Quantified (weakeningSubstitution)
variable {P G} {h : History S N P G} {side : Context S N P G}
    {fs : List (Equational.Fact S N G)} {c : Formula S N P G}

theorem Routes.facts {v} (e : FactTree h.terms fs v) :
    Routes (Tree.facts (h := h) e) := by
  intro g u rest p f hp hq fp fq
  change (p.routeFacts e (f.unmap Formula.fact fs)).tree.shape = _
  have key := f.unmap_index Formula.fact fs
  generalize f.unmap Formula.fact fs = view at key |-
  cases view with
  | found j eq =>
    change j.index = f.index at key
    rw [<- key]
    simp only [Tree.routeFacts.eq_def, ReductionResult.shape_cast]
    exact p.shape_pureCut (.facts e) j eq.symm hp hq fp

theorem Routes.rewrite {b} (e : InstanceTree h fs b c)
    (q : Tree .full h side b) (ih : Routes q) :
    Routes (Tree.rewrite e q) := by
  intro g u rest p f hp hq fp fq
  simp only [Tree.check, Bool.and_eq_true] at hq
  change (p.routeRewrite e q (fun i => p.consumerCut q i)
    (f.split (fs.map Formula.fact) side)).tree.shape = _
  have key := f.split_index (fs.map Formula.fact) side
  generalize f.split (fs.map Formula.fact) side = part at key |-
  cases part with
  | left i =>
    change i.index = f.index at key
    have loc := i.unmap_index Formula.fact fs
    rw [<- key, Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    have bound := i.index_lt
    rw [List.length_map] at bound
    simp only [bound, ite_true, Tree.routeRewrite.eq_def]
    generalize i.unmap Formula.fact fs = view at loc |-
    cases view with
    | found j eq =>
      change j.index = i.index at loc
      rw [<- loc]
      exact p.shape_pureCut (.rewrite e q) j eq.symm hp (Bool.and_eq_true_iff.mpr hq) fp
  | right i =>
    change (fs.map Formula.fact).length + i.index = f.index at key
    rw [List.length_map] at key
    rw [<- key, Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Nat.not_lt_of_ge (Nat.le_add_right _ _), ite_false, Nat.add_sub_cancel_left,
      Tree.routeRewrite.eq_def, Tree.shape, Permutation.route_swapPrefix, List.length_map,
      Tree.shape_width, ih p i hp hq.2 fp fq]

theorem Routes.absurdFacts (e : ConflictTree h.terms fs) :
    Routes (Tree.absurdFacts (h := h) (c := c) (g := side) e) := by
  intro g u rest p f hp hq fp fq
  change (p.routeAbsurd e (c := c)
    (f.split (fs.map Formula.fact) side)).tree.shape = _
  have key := f.split_index (fs.map Formula.fact) side
  generalize f.split (fs.map Formula.fact) side = part at key |-
  cases part with
  | left i =>
    change i.index = f.index at key
    have loc := i.unmap_index Formula.fact fs
    rw [<- key, Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    have bound := i.index_lt
    rw [List.length_map] at bound
    simp only [bound, ite_true, Tree.routeAbsurd.eq_def]
    generalize i.unmap Formula.fact fs = view at loc |-
    cases view with
    | found j eq =>
      change j.index = i.index at loc
      rw [<- loc]
      exact p.shape_pureCut (.absurd e) j eq.symm hp hq fp
  | right i =>
    change (fs.map Formula.fact).length + i.index = f.index at key
    rw [List.length_map] at key
    rw [<- key, Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Nat.not_lt_of_ge (Nat.le_add_right _ _), ite_false,
      Tree.routeAbsurd.eq_def, Tree.shape, Permutation.route_swapPrefix, List.length_map,
      Tree.shape_width, List.length_append, i.length, Nat.add_sub_cancel]

theorem Routes.blockR {s} {allowed : List.Mem s N} {bodies : Context S N P (s :: G)}
    {b : Formula S N P (s :: G)} (q : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s side)
      b)
    (ih : Routes q) :
    Routes (Tree.blockR (bodies := bodies) (g := side) q) := by
  intro g u rest p f hp hq fp fq
  change (p.routeBlockR (bodies := bodies) (side := side) q
    (fun i => (p.enterFresh s allowed).tree.consumerCut q
      ((i.map (Formula.substitute (weakeningSubstitution s))).appendLeft bodies))
    (f.split (bodies.map (Formula.nabla s allowed)) side)).tree.shape = _
  have key := f.split_index (bodies.map (Formula.nabla s allowed)) side
  generalize f.split (bodies.map (Formula.nabla s allowed)) side = part at key |-
  cases part with
  | left i =>
    change i.index = f.index at key
    have loc := i.unmap_index (Formula.nabla s allowed) bodies
    rw [<- key, Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    have bound := i.index_lt
    rw [List.length_map] at bound
    simp only [bound, ite_true, Tree.routeBlockR.eq_def]
    generalize i.unmap (Formula.nabla s allowed) bodies = view at loc |-
    cases view with
    | found j eq =>
      change j.index = i.index at loc
      rw [<- loc]
      cases eq
      exact p.shape_genericRightCut q j hp hq fp
  | right i =>
    change (bodies.map (Formula.nabla s allowed)).length + i.index = f.index at key
    rw [List.length_map] at key
    rw [<- key, Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Nat.not_lt_of_ge (Nat.le_add_right _ _), ite_false, Nat.add_sub_cancel_left,
      Tree.shape_width]
    erw [Tree.routeBlockR.eq_def]
    simp only [Tree.shape, Permutation.route_swapPrefix, List.length_map,
      ReductionResult.exchange, weakenTerm]
    let lifted := p.enterFresh s allowed
    have step := ih lifted.tree ((i.map (Formula.substitute (weakeningSubstitution s))).appendLeft bodies)
      (lifted.acceptance hp) hq (lifted.cutEq.trans fp) fq
    simp only [lifted, Tree.shape_enterFresh p s allowed hp] at step
    erw [Focus.index_left, Focus.index_map] at step
    erw [ReductionResult.shape_cast]
    simp only [Tree.shape, Permutation.route_swapPrefix, List.length_map]
    erw [step]
    rfl

theorem Routes.blockL {s} {allowed : List.Mem s N} {bodies : Context S N P (s :: G)}
    (q : Tree .full (.fresh s allowed h) (bodies ++ weakenTerm s side)
      (c.substitute (weakeningSubstitution s)))
    (ih : Routes q) :
    Routes (Tree.blockL (bodies := bodies) (g := side) (c := c) q) := by
  intro g u rest p f hp hq fp fq
  change (p.routeBlockL (bodies := bodies) (side := side) q
    (fun i => (p.enterFresh s allowed).tree.consumerCut q
      ((i.map (Formula.substitute (weakeningSubstitution s))).appendLeft bodies))
    (f.split (bodies.map (Formula.nabla s allowed)) side)).tree.shape = _
  have key := f.split_index (bodies.map (Formula.nabla s allowed)) side
  generalize f.split (bodies.map (Formula.nabla s allowed)) side = part at key |-
  cases part with
  | left i =>
    change i.index = f.index at key
    have loc := i.unmap_index (Formula.nabla s allowed) bodies
    rw [<- key, Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    have bound := i.index_lt
    rw [List.length_map] at bound
    simp only [bound, ite_true, Tree.routeBlockL.eq_def]
    generalize i.unmap (Formula.nabla s allowed) bodies = view at loc |-
    cases view with
    | found j eq =>
      change j.index = i.index at loc
      rw [<- loc]
      cases eq
      exact p.shape_genericLeftCut q j hp hq fp
  | right i =>
    change (bodies.map (Formula.nabla s allowed)).length + i.index = f.index at key
    rw [List.length_map] at key
    rw [<- key, Tree.shape]
    conv => rhs; rw [Skeleton.consume.eq_def]
    simp only [Nat.not_lt_of_ge (Nat.le_add_right _ _), ite_false, Nat.add_sub_cancel_left,
      Tree.shape_width]
    erw [Tree.routeBlockL.eq_def]
    simp only [Tree.shape, Permutation.route_swapPrefix, List.length_map,
      ReductionResult.exchange, weakenTerm]
    let lifted := p.enterFresh s allowed
    have step := ih lifted.tree ((i.map (Formula.substitute (weakeningSubstitution s))).appendLeft bodies)
      (lifted.acceptance hp) hq (lifted.cutEq.trans fp) fq
    simp only [lifted, Tree.shape_enterFresh p s allowed hp] at step
    erw [Focus.index_left, Focus.index_map] at step
    erw [ReductionResult.shape_cast]
    simp only [Tree.shape, Permutation.route_swapPrefix, List.length_map]
    erw [step]
    rfl


end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
