import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.EvidenceCost

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.EvidenceCost
open Skeleton
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

private theorem maxBound {a b c d : Nat} (l : a <= c) (r : b <= d) : max a b <= max c d := by omega

private theorem fork {n i : Nat} {p q : Skeleton} (l : Routed n p i) (r : Routed n q i) :
    Routed n (.withR p q) i := by
  rw [Routed, consume.eq_def]
  exact .intro (.intro l.1 r.1) (.intro (maxBound l.2.1 r.2.1)
    (fun j => maxBound (l.2.2 j) (r.2.2 j)))

private theorem branching {n i : Nat} {p q : Skeleton} (l : Routed n p (i+1)) (r : Routed n q (i+1)) :
    Routed n (.plusL p q) (i+1) := by
  rw [Routed, consume.eq_def]
  refine .intro (.intro l.1 r.1) (.intro (maxBound l.2.1 r.2.1) ?_)
  intro j
  let k := ((Route.front n).pull ((Route.front n).reverse.pull j).1).1
  have eq : k = j := Route.cancel_reverse _ _
  change max (demand _ k) (demand _ k) <= max _ _
  rw [eq]
  exact maxBound (l.2.2 _) (r.2.2 _)

private theorem tensorLeft {n i : Nat} {p q : Skeleton} (go : i < p.width)
    (sz : (consume (.facts n) p i).width = n + (p.width-1)) (left : Routed n p i) (free : q.active = false) :
    Routed n (.tensorR p q) i := by
  rw [Routed, consume.eq_def]
  simp only [go, ite_true]
  refine .intro (.intro left.1 (only_free free)) (.intro ?_ ?_)
  . simp only [work, work_free free, demand, go, ite_true, Nat.max_zero]
    exact left.2.1
  . intro j
    have bound := left.2.2 j
    simp only [demand, sz, origin, Route.skipAt] at bound |-
    grind

private theorem tensorRight {n i : Nat} {p q : Skeleton} (go : p.width <= i)
    (right : Routed n q (i-p.width)) (free : p.active = false) :
    Routed n (.tensorR p q) i := by
  rw [Routed, consume.eq_def]
  simp only [Nat.not_lt_of_ge go, ite_false]
  refine .intro (.intro (only_free free) right.1) (.intro ?_ ?_)
  . simp only [work, work_free free, demand, Nat.not_lt_of_ge go, ite_false, Nat.zero_max]
    exact right.2.1
  . intro j
    have bound := right.2.2 (((Route.swapBlocks p.width n).pull j).1 - p.width)
    simp only [demand, width, origin, Route.skipAt, Route.swap_index] at bound |-
    grind

private theorem argument {n i : Nat} {p q : Skeleton} (go : i < p.width)
    (sz : (consume (.facts n) p i).width = n + (p.width-1)) (left : Routed n p i) (free : q.active = false) :
    Routed n (.lolliL p q) (i+1) := by
  rw [Routed, consume.eq_def]
  simp only [go, ite_true]
  refine .intro (.intro left.1 (only_free free)) (.intro ?_ ?_)
  . simp only [work, work_free free, demand, Nat.max_zero, Nat.succ_ne_zero, ite_false,
      Nat.succ_le_of_lt go, ite_true, Nat.add_sub_cancel]
    exact left.2.1
  . intro j
    have bound := left.2.2 (((Route.front n).reverse.pull j).1 - 1)
    simp only [demand, sz, origin, Route.skipAt, width, Route.back_index] at bound |-
    grind

private theorem continuation {n i : Nat} {p q : Skeleton} (go : p.width <= i)
    (right : Routed n q (i-p.width+1)) (free : p.active = false) :
    Routed n (.lolliL p q) (i+1) := by
  rw [Routed, consume.eq_def]
  simp only [Nat.not_lt_of_ge go, ite_false]
  refine .intro (.intro (only_free free) right.1) (.intro ?_ ?_)
  . have bound := right.2.1
    simp only [work, work_free free, demand, Nat.zero_max]
    grind
  . intro j
    have bound := right.2.2 ((Route.front n).pull (((Route.swapBlocks (p.width+1) n).pull j).1 - p.width)).1
    simp only [demand, origin, Route.skipAt, width, Route.front_index, Route.swap_index] at bound |-
    grind

private theorem contractTail {n i : Nat} {p : Skeleton} (child : Routed n p (i+2)) :
    Routed n (.contractFact p) (i+1) := by
  rw [Routed, consume.eq_def]
  refine .intro child.1 (.intro ?_ ?_)
  . simpa only [work, demand, Nat.succ_ne_zero, ite_false] using child.2.1
  . intro j
    have first := child.2.2 n
    have second := child.2.2 (n+1)
    have side := child.2.2 (((Route.swapBlocks n 2).pull (((Route.front n).reverse.pull j).1+1)).1)
    simp only [demand, origin, Route.skipAt, width, Route.back_index, Route.swap_index] at first second side |-
    grind

private theorem block {n i k : Nat} {p : Skeleton} (child : Routed n p (k+i)) :
    Routed n (.blockR k p) (k+i) := by
  rw [Routed, consume.eq_def]
  simp only [Nat.not_lt_of_ge (Nat.le_add_right k i), ite_false, Nat.add_sub_cancel_left, width]
  refine .intro child.1 (.intro child.2.1 ?_)
  intro j
  refine Nat.le_trans (child.2.2 _) (Nat.le_of_eq (congrArg (demand p) ?_))
  simp only [Route.swap_index, origin, Route.skipAt]
  grind

private theorem rewriteTail {n i k : Nat} {p : Skeleton} (child : Routed n p i) :
    Routed n (.rewrite k p) (k+i) := by
  rw [Routed, consume.eq_def]
  simp only [Nat.not_lt_of_ge (Nat.le_add_right k i), ite_false, Nat.add_sub_cancel_left, width]
  refine .intro child.1 (.intro ?_ ?_)
  . simp only [work, demand, Nat.not_lt_of_ge (Nat.le_add_right k i), ite_false, Nat.add_sub_cancel_left]
    exact child.2.1
  . intro j
    have side := child.2.2 (((Route.swapBlocks k n).pull j).1 - k)
    simp only [demand, origin, Route.skipAt, Route.swap_index] at side |-
    grind

private theorem rewriteHead {n i k : Nat} {p : Skeleton} (head : i < k) (free : p.active = false) :
    Routed n (.rewrite k p) i := by
  rw [Routed, consume.eq_def]
  simp only [head, ite_true, Skeleton.pure]
  refine .intro (only_free (p := .rewrite _ p) free) (.intro ?_ ?_)
  . change work p <= _
    rw [work_free free]
    exact Nat.zero_le _
  . intro j
    simp only [demand, origin, Route.skipAt]
    grind

private theorem blockLeft {n i k : Nat} {p : Skeleton} (child : Routed n p (k+i)) :
    Routed n (.blockL k p) (k+i) := by
  have same := block child
  rw [Routed, consume.eq_def] at same |-
  simp only [Nat.not_lt_of_ge (Nat.le_add_right k i), ite_false] at same |-
  exact same

private theorem lambda {n i} {p : Skeleton} (child : Routed n p (i+1)) :
    Routed n (.lolliR p) i := by
  rw [Routed, consume.eq_def]
  refine .intro child.1 (.intro child.2.1 ?_)
  intro j
  refine Nat.le_trans (child.2.2 _) (Nat.le_of_eq (congrArg (demand p) ?_))
  simp only [width, Route.front_index, origin, Route.skipAt]
  grind

private theorem oneTail {n i} {p : Skeleton} (child : Routed n p i) :
    Routed n (.oneL p) (i+1) := by
  rw [Routed, consume.eq_def]
  refine .intro child.1 (.intro ?_ ?_)
  . simp only [demand, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    exact child.2.1
  . intro j
    have side := child.2.2 (((Route.front n).reverse.pull j).1 - 1)
    simp only [demand, origin, Route.skipAt, width, Route.back_index] at side |-
    grind

private theorem pairTail {n i} {p : Skeleton} (child : Routed n p (i+2)) :
    Routed n (.tensorL p) (i+1) := by
  rw [Routed, consume.eq_def]
  refine .intro child.1 (.intro ?_ ?_)
  . simp only [demand, Nat.succ_ne_zero, ite_false]
    exact child.2.1
  . intro j
    have side := child.2.2 (((Route.swapBlocks n 2).pull (((Route.front n).reverse.pull j).1+1)).1)
    simp only [demand, origin, Route.skipAt, width, Route.back_index, Route.swap_index] at side |-
    grind

private theorem singleTail {n i} {p : Skeleton} (child : Routed n p (i+1)) :
    Routed n (.withL1 p) (i+1) := by
  rw [Routed, consume.eq_def]
  refine .intro child.1 (.intro child.2.1 ?_)
  intro j
  simp only [demand, width, Route.cancel_reverse]
  exact child.2.2 _

private def Pure : Formula S N P G -> Prop
  | .fixed (.equal _ _) | .fixed (.fresh _ _ _ _) => True
  | _ => False

private theorem view {a : Formula S N P G} (pure : Pure a) :
    Exists fun f => a = Formula.fact f := by
  cases a <;> try contradiction
  rename_i b
  cases b <;> try contradiction
  . exact .intro (.equal _ _) rfl
  . exact .intro (.fresh _ _ _) rfl

private theorem liftTerm {a : Formula S N P G} (s : Ty S.arity) (pure : Pure a) :
    Pure (a.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)) := by
  let .intro f eq := view pure
  subst a; cases f <;> trivial

private theorem liftPred {a : Formula S N P G} (K : List (Ty S.arity)) (pure : Pure a) :
    Pure (a.rename (Q := K :: P) (fun j => .there j)) := by
  let .intro f eq := view pure
  subst a; cases f <;> trivial

/-- The width of a substituted branch is independent of which proof of
    the fact we use. A hypothesis at that width supplies the typing witness. -/
private theorem branchWidth {g a rest c} (p : Tree .full h g c) (i : Focus a g rest)
    (pure : Pure a) (ok : p.check = true) (free : p.hasCut = false) (m : Nat) :
    (consume (.facts (m+1)) p.shape i.index).width = m+1+(p.shape.width-1) := by
  let .intro f eq := view pure
  subst a
  let facts := f :: List.replicate m f
  let v : Tree .full h (facts.map Formula.fact) (.fact f) := .facts (.hyp .head)
  have shape : v.shape = .facts (m+1) := by simp [v, facts, Tree.shape]
  rw [<- shape, <- Tree.shape_consumerCut v p i rfl ok rfl free, Tree.shape_width,
    Tree.shape_width, i.length]
  simp [facts]; omega

private def ctx {g a} (_ : Tree .full h g a) := g

private theorem typedRoute {g c} (p : Tree .full h g c) (m : Nat) :
    forall {a rest} (i : Focus a g rest), Pure a -> p.check = true -> p.hasCut = false ->
    Routed (m+1) p.shape i.index := by
  induction p <;> intro a rest i pure ok free
  case cut => cases free
  case id => exact .intro trivial (.intro (Nat.le_refl 0) (fun _ => Nat.le_refl 0))
  case oneR => cases i
  case topR => exact .intro trivial (.intro (Nat.le_refl 0) (fun _ => Nat.le_refl 0))
  case facts => exact .intro trivial (.intro (Nat.le_refl 0) (fun _ => Nat.le_refl 0))
  case exchange r p ih =>
    apply pull
    rw [r.route_pull i]
    exact ih _ pure ok free
  case zeroL =>
    cases i with
    | head => contradiction
    | tail j => exact .intro trivial (.intro (Nat.le_refl 0) (fun _ => Nat.le_refl 0))
  case absurdFacts =>
    rw [Routed, Tree.shape, consume.eq_def]
    dsimp only
    split <;> exact .intro trivial (.intro (Nat.le_refl 0) (fun _ => Nat.le_refl 0))
  case lolliR p ih => exact lambda (ih (.tail i) pure ok free)
  case promote p ih => exact ih i pure (Bool.and_eq_true_iff.mp ok).2 free
  case withR p q l r =>
    let .intro left right := Bool.and_eq_true_iff.mp ok
    let .intro lp rp := Bool.or_eq_false_iff.mp free
    exact fork (l i pure left lp) (r i pure right rp)
  case plusL p q l r =>
    cases i with
    | head => contradiction
    | tail j =>
      let .intro left right := Bool.and_eq_true_iff.mp ok
      let .intro lp rp := Bool.or_eq_false_iff.mp free
      exact branching (l (.tail j) pure left lp) (r (.tail j) pure right rp)
  case tensorR p q l r =>
    let .intro left right := Bool.and_eq_true_iff.mp ok
    let .intro lp rp := Bool.or_eq_false_iff.mp free
    have pos := i.split_index (ctx p) (ctx q)
    cases side : i.split (ctx p) (ctx q) with
    | left j =>
      rw [side] at pos
      rw [show i.index = j.index from pos.symm]
      exact tensorLeft (by rw [Tree.shape_width]; exact j.index_lt) (branchWidth p j pure left lp m)
        (l j pure left lp) (q.shape_active.trans rp)
    | right j =>
      rw [side] at pos
      rw [show i.index = (ctx p).length + j.index from pos.symm]
      apply tensorRight _ _ (p.shape_active.trans lp)
      . rw [Tree.shape_width]; exact Nat.le_add_right _ _
      . rw [Tree.shape_width, ctx, Nat.add_sub_cancel_left]; exact r j pure right rp
  case lolliL p q l r =>
    cases i with
    | head => contradiction
    | tail j =>
      let .intro left right := Bool.and_eq_true_iff.mp ok
      let .intro lp rp := Bool.or_eq_false_iff.mp free
      have pos := j.split_index (ctx p) (ctx q).tail
      cases side : j.split (ctx p) (ctx q).tail with
      | left k =>
        rw [side] at pos
        rw [Focus.index, show j.index = k.index from pos.symm]
        exact argument (by rw [Tree.shape_width]; exact k.index_lt) (branchWidth p k pure left lp m)
          (l k pure left lp) (q.shape_active.trans rp)
      | right k =>
        rw [side] at pos
        rw [Focus.index, show j.index = (ctx p).length + k.index from pos.symm]
        apply continuation _ _ (p.shape_active.trans lp)
        . rw [Tree.shape_width]; exact Nat.le_add_right _ _
        . rw [Tree.shape_width, ctx, Nat.add_sub_cancel_left]; exact r (.tail k) pure right rp
  case contractFact f p ih =>
    cases i with
    | head => exact duplicate m (p.shape_active.trans free)
    | tail j => exact contractTail (ih (.tail (.tail j)) pure ok free)
  case factL f p ih =>
    cases i with
    | head => exact discard _ (p.shape_active.trans free)
    | tail j => exact oneTail (ih j pure ok free)
  case factR _ p ih => exact ih i pure (Bool.and_eq_true_iff.mp ok).2 free
  case rewrite =>
    rename_i fs g a b e p ih
    have pos := i.split_index (fs.map Formula.fact) g
    cases side : i.split (fs.map Formula.fact) g with
    | left j =>
      rw [side] at pos
      have lt : i.index < fs.length := by
        rw [show i.index = j.index from pos.symm]
        simpa using j.index_lt
      exact rewriteHead lt (p.shape_active.trans free)
    | right j =>
      rw [side] at pos
      simp only [Focus.Split.locate, List.length_map] at pos
      rw [<- pos]
      exact rewriteTail (ih j pure (Bool.and_eq_true_iff.mp ok).2 free)
  case allR p ih =>
    rename_i s _ _ _
    have step := ih (i.map (Formula.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
      (liftTerm s pure) ok free
    erw [Focus.index_map] at step
    exact step
  case allPredR p ih =>
    rename_i k _ _ _
    have step := ih (i.map (Formula.rename (Q := k :: _) (fun j => .there j))) (liftPred k pure) ok free
    erw [Focus.index_map] at step
    exact step
  case exL p ih =>
    rename_i s _ _ _ _
    cases i with
    | head => contradiction
    | tail j =>
      have step := ih (.tail (j.map (Formula.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))))
        (liftTerm s pure) ok free
      erw [Focus.index, Focus.index_map] at step
      exact singleTail step
  case exPredL p ih =>
    rename_i k _ _ _ _
    cases i with
    | head => contradiction
    | tail j =>
      have step := ih (.tail (j.map (Formula.rename (Q := k :: _) (fun u => .there u)))) (liftPred k pure) ok free
      erw [Focus.index, Focus.index_map] at step
      exact singleTail step
  case blockR p ih | blockL p ih =>
    rename_i s allowed _ bodies side _
    have pos := i.split_index (bodies.map (Formula.nabla s allowed)) side
    generalize i.split (bodies.map (Formula.nabla s allowed)) side = choice at pos
    cases choice with
    | left j =>
      cases j.unmap (Formula.nabla s allowed) bodies with
      | found _ eq => rw [<- eq] at pure; contradiction
    | right j =>
      simp only [Focus.Split.locate, List.length_map] at pos
      rw [<- pos]
      have step := ih ((j.map (Formula.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))).appendLeft bodies)
        (liftTerm s pure) ok free
      erw [Focus.index_left, Focus.index_map] at step
      first | exact block step | exact blockLeft step
  all_goals rename_i ih
  all_goals first
    | exact ih i pure ok free
    | cases i with
      | head => contradiction
      | tail j => first
        | exact oneTail (ih j pure ok free)
        | exact pairTail (ih (.tail (.tail j)) pure ok free)
        | exact singleTail (ih (.tail j) pure ok free)

theorem route {g a d c} (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    {m} (producer : p.shape = .facts (m+1)) (ok : q.check = true) (free : q.hasCut = false) :
    Routed (m+1) q.shape 0 := by
  have fact : Pure a := by
    cases p <;> try cases producer
    rename_i f _
    cases f <;> trivial
  exact typedRoute q m .head fact ok free

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.EvidenceCost
