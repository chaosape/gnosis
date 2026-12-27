import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteHead
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.PureConsumer

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Rewriting pure evidence consumes a factR producer's resource proof once.
    Only the finite fact certificates are transformed. -/
def Tree.rewritePure {P G} {h : History S N P G} {fs g a f k ok}
    (e : InstanceResult h fs a (.fact k) ok) (action : FactRewrite h.terms fs f k ok)
    (p : Tree .full h g a) (same : a = Formula.fact f) :
    ReductionResult h (fs.map Formula.fact ++ g) (.fact k) (ok && p.check) := by
  match p with
  | .id =>
    cases same
    let out := action.run (FactTree.hyp (fs := [f]) .head)
    have result : ReductionResult h ((fs ++ [f]).map Formula.fact) (.fact k) (ok && true) :=
      .mk (.facts out.val) (fun accepted => out.property (Bool.and_eq_true_iff.mp accepted).1 rfl)
    exact result.castContext (by rw [List.map_append]; rfl)
  | .facts (fs := pre) evidence =>
    have eq := factInjective same
    cases eq
    let out := action.run evidence
    have result : ReductionResult h ((fs ++ pre).map Formula.fact) (.fact k) (ok && evidence.check) :=
      .mk (.facts out.val) (fun accepted => out.property
        (Bool.and_eq_true_iff.mp accepted).1 (Bool.and_eq_true_iff.mp accepted).2)
    exact result.castContext (by rw [List.map_append])
  | .factR evidence resource =>
    have eq := factInjective same
    cases eq
    let out := action.run evidence
    have facts : ReductionResult h ((fs ++ []).map Formula.fact) (.fact k) (ok && evidence.check) :=
      .mk (.facts out.val) (fun accepted => out.property
        (Bool.and_eq_true_iff.mp accepted).1 (Bool.and_eq_true_iff.mp accepted).2)
    let adjusted := facts.castContext (by rw [List.append_nil])
    have result : ReductionResult h (g ++ fs.map Formula.fact) (.fact k)
        (ok && (evidence.check && resource.check)) :=
      .mk (.cut resource (.oneL adjusted.tree)) (by
        intro accepted
        have hp := Bool.and_eq_true_iff.mp accepted
        have hr := Bool.and_eq_true_iff.mp hp.2
        exact Bool.and_eq_true_iff.mpr (.intro (Bool.and_eq_true_iff.mpr (.intro rfl hr.2))
          (adjusted.acceptance (Bool.and_eq_true_iff.mpr (.intro hp.1 hr.1)))))
    exact result.exchange (Permutation.appendComm _ _)
  | other => exact .mk (.rewrite e.evidence other) (fun accepted =>
      Bool.and_eq_true_iff.mpr (.intro (e.acceptance (Bool.and_eq_true_iff.mp accepted).1)
        (Bool.and_eq_true_iff.mp accepted).2))

/-- Push an equality instance through a matching right introduction. Pure
    evidence may be shared; the producer's linear context is never copied. -/
def Tree.rewriteByHead {P G} {h : History S N P G} {fs g a b ok}
    (view : RewriteHead h fs ok a b) (e : InstanceResult h fs a b ok) (p : Tree .full h g a) :
    ReductionResult h (fs.map Formula.fact ++ g) b (ok && p.check) := by
  cases view with
  | fact action => exact p.rewritePure e action rfl
  | same =>
    let weakened := Tree.weakenReusable (fs.map Formula.fact) (factContextReusable fs) p
    exact .mk weakened.tree (fun accepted => weakened.acceptance (Bool.and_eq_true_iff.mp accepted).2)
  | bang inner =>
    match p with
    | .promote (Gamma := g) child =>
      exact .mk (.promote (.rewrite inner.evidence child)) (by
        intro ok
        have accepted := Bool.and_eq_true_iff.mp ok
        have hp := Bool.and_eq_true_iff.mp accepted.2
        apply Bool.and_eq_true_iff.mpr
        refine .intro ?_ (Bool.and_eq_true_iff.mpr (.intro (inner.acceptance accepted.1) hp.2))
        simp only [reusable, List.all_append, Bool.and_eq_true]
        exact .intro (factContextReusable fs) hp.1)
    | other => exact .mk (.rewrite e.evidence other) (fun accepted =>
        Bool.and_eq_true_iff.mpr (.intro (e.acceptance (Bool.and_eq_true_iff.mp accepted).1)
          (Bool.and_eq_true_iff.mp accepted).2))
  | tensor left right =>
    match p with
    | .tensorR (Gamma := x) (Delta := y) p q =>
      let split := Tree.tensorR (.rewrite left.evidence p) (.rewrite right.evidence q)
      let grouped := Tree.exchange (Permutation.interleave (fs.map Formula.fact) x (fs.map Formula.fact) y) split
      have result : ReductionResult h ((fs.map Formula.fact ++ fs.map Formula.fact) ++ (x ++ y)) _
          (ok && (p.check && q.check)) := .mk grouped (by
        intro accepted
        have he := Bool.and_eq_true_iff.mp accepted
        have hp := Bool.and_eq_true_iff.mp he.2
        exact Bool.and_eq_true_iff.mpr (.intro
          (Bool.and_eq_true_iff.mpr (.intro (left.acceptance he.1) hp.1))
          (Bool.and_eq_true_iff.mpr (.intro (right.acceptance he.1) hp.2))))
      let arranged := result.castContext (List.append_assoc _ _ _)
      let contracted := Tree.contractReusable (fs.map Formula.fact) (factContextReusable fs) arranged.tree
      exact .mk contracted.tree (fun accepted => contracted.acceptance (arranged.acceptance accepted))

    | other => exact .mk (.rewrite e.evidence other) (fun accepted =>
        Bool.and_eq_true_iff.mpr (.intro (e.acceptance (Bool.and_eq_true_iff.mp accepted).1)
          (Bool.and_eq_true_iff.mp accepted).2))
  | conj left right =>
    match p with
    | .withR p q =>
      exact .mk (.withR (.rewrite left.evidence p) (.rewrite right.evidence q)) (by
        intro ok
        have accepted := Bool.and_eq_true_iff.mp ok
        have hp := Bool.and_eq_true_iff.mp accepted.2
        exact Bool.and_eq_true_iff.mpr (.intro
          (Bool.and_eq_true_iff.mpr (.intro (left.acceptance accepted.1) hp.1))
          (Bool.and_eq_true_iff.mpr (.intro (right.acceptance accepted.1) hp.2))))
    | other => exact .mk (.rewrite e.evidence other) (fun accepted =>
        Bool.and_eq_true_iff.mpr (.intro (e.acceptance (Bool.and_eq_true_iff.mp accepted).1)
          (Bool.and_eq_true_iff.mp accepted).2))
  | plus left right =>
    match p with
    | .plusR1 p =>
      exact .mk (.plusR1 (.rewrite left.evidence p)) (by
        intro ok
        have accepted := Bool.and_eq_true_iff.mp ok
        exact Bool.and_eq_true_iff.mpr (.intro (left.acceptance accepted.1) accepted.2))
    | .plusR2 p =>
      exact .mk (.plusR2 (.rewrite right.evidence p)) (by
        intro ok
        have accepted := Bool.and_eq_true_iff.mp ok
        exact Bool.and_eq_true_iff.mpr (.intro (right.acceptance accepted.1) accepted.2))
    | other => exact .mk (.rewrite e.evidence other) (fun accepted =>
        Bool.and_eq_true_iff.mpr (.intro (e.acceptance (Bool.and_eq_true_iff.mp accepted).1)
          (Bool.and_eq_true_iff.mp accepted).2))
  | ex inner =>
    match p with
    | .exR value child =>
      let inst := inner.termInstance value
      exact .mk (.exR value (.rewrite inst.evidence child)) (fun accepted =>
        Bool.and_eq_true_iff.mpr (.intro (inst.acceptance (Bool.and_eq_true_iff.mp accepted).1)
          (Bool.and_eq_true_iff.mp accepted).2))
    | other => exact .mk (.rewrite e.evidence other) (fun accepted =>
        Bool.and_eq_true_iff.mpr (.intro (e.acceptance (Bool.and_eq_true_iff.mp accepted).1)
          (Bool.and_eq_true_iff.mp accepted).2))
  | exPred inner =>
    match p with
    | .exPredR value child =>
      let inst := inner.predicateInstance value
      exact .mk (.exPredR value (.rewrite inst.evidence child)) (fun accepted =>
        Bool.and_eq_true_iff.mpr (.intro (inst.acceptance (Bool.and_eq_true_iff.mp accepted).1)
          (Bool.and_eq_true_iff.mp accepted).2))
    | other => exact .mk (.rewrite e.evidence other) (fun accepted =>
        Bool.and_eq_true_iff.mpr (.intro (e.acceptance (Bool.and_eq_true_iff.mp accepted).1)
          (Bool.and_eq_true_iff.mp accepted).2))
  | @all s a b inner =>
    match p with
    | .allR (g := resources) child =>
      have result : ReductionResult (.ordinary s h)
          ((fs.map (Equational.Fact.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))).map Formula.fact ++
            weakenTerm s resources) b (ok && child.check) :=
        .mk (.rewrite inner.evidence child) (fun accepted => Bool.and_eq_true_iff.mpr
          (.intro (inner.acceptance (Bool.and_eq_true_iff.mp accepted).1) (Bool.and_eq_true_iff.mp accepted).2))
      let adjusted := result.castContext (show _ = weakenTerm s (fs.map Formula.fact ++ resources) from by
        simp only [weakenTerm, List.map_append, List.map_map, Function.comp_def, Formula.factSubstitute])
      exact .mk (.allR adjusted.tree) adjusted.acceptance
    | other => exact .mk (.rewrite e.evidence other) (fun accepted =>
        Bool.and_eq_true_iff.mpr (.intro (e.acceptance (Bool.and_eq_true_iff.mp accepted).1)
          (Bool.and_eq_true_iff.mp accepted).2))
  | @allPred K a b inner =>
    match p with
    | .allPredR (g := resources) child =>
      have result : ReductionResult (.predicate K h)
          (fs.map Formula.fact ++ weakenPredicate K resources) b (ok && child.check) :=
        .mk (.rewrite inner.evidence child) (fun accepted => Bool.and_eq_true_iff.mpr
          (.intro (inner.acceptance (Bool.and_eq_true_iff.mp accepted).1) (Bool.and_eq_true_iff.mp accepted).2))
      let adjusted := result.castContext (show _ = weakenPredicate K (fs.map Formula.fact ++ resources) from by
        simp only [weakenPredicate, List.map_append, List.map_map, Function.comp_def, Formula.factRename])
      exact .mk (.allPredR adjusted.tree) adjusted.acceptance
    | other => exact .mk (.rewrite e.evidence other) (fun accepted =>
        Bool.and_eq_true_iff.mpr (.intro (e.acceptance (Bool.and_eq_true_iff.mp accepted).1)
          (Bool.and_eq_true_iff.mp accepted).2))
  | @nabla s a b allowed inner =>
    match p with
    | .blockR (bodies := bodies) (g := resources) child =>
      have result : ReductionResult (.fresh s allowed h)
          ((fs.map (Equational.Fact.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))).map Formula.fact ++
            (bodies ++ weakenTerm s resources)) b (ok && child.check) :=
        .mk (.rewrite inner.evidence child) (fun accepted => Bool.and_eq_true_iff.mpr
          (.intro (inner.acceptance (Bool.and_eq_true_iff.mp accepted).1) (Bool.and_eq_true_iff.mp accepted).2))
      let routed := result.exchange (Permutation.swapPrefix _ bodies (weakenTerm s resources))
      let adjusted := routed.castContext (show _ = bodies ++ weakenTerm s (fs.map Formula.fact ++ resources) from by
        simp only [weakenTerm, List.map_append, List.map_map, Function.comp_def, Formula.factSubstitute])
      have closed : ReductionResult h (bodies.map (.nabla s allowed) ++ (fs.map Formula.fact ++ resources))
          (.nabla s allowed b) (ok && child.check) :=
        .mk (.blockR adjusted.tree) adjusted.acceptance
      exact closed.exchange (Permutation.swapPrefix _ (fs.map Formula.fact) resources)
    | other => exact .mk (.rewrite e.evidence other) (fun accepted =>
        Bool.and_eq_true_iff.mpr (.intro (e.acceptance (Bool.and_eq_true_iff.mp accepted).1)
          (Bool.and_eq_true_iff.mp accepted).2))
  | @lolli a b c d left right =>
    match p with
    | .lolliR (Gamma := resources) child =>
      let argument := Tree.rewrite left.reverse.evidence (Tree.id (m := .full) (g := h) (A := b))
      let body := Tree.rewrite right.evidence (Tree.cut argument child)
      have result : ReductionResult h (fs.map Formula.fact ++ ((fs.map Formula.fact ++ [b]) ++ resources)) d
          (ok && child.check) := .mk body (by
        intro accepted
        have he := Bool.and_eq_true_iff.mp accepted
        simp only [body, argument, Tree.check, fullMode, Bool.true_and, Bool.and_true, Bool.and_eq_true]
        exact .intro (right.acceptance he.1) (.intro (left.reverse.acceptance he.1) he.2))
      let arranged := result.castContext (show _ = (fs.map Formula.fact ++ fs.map Formula.fact) ++ (b :: resources) from by
        simp only [List.append_assoc, List.cons_append, List.nil_append])
      let exposed := arranged.exchange (Permutation.pullFront b (fs.map Formula.fact ++ fs.map Formula.fact) resources)
      have closed : ReductionResult h ((fs.map Formula.fact ++ fs.map Formula.fact) ++ resources)
          (.lolli b d) (ok && child.check) := .mk (.lolliR exposed.tree) exposed.acceptance
      let adjusted := closed.castContext (List.append_assoc _ _ _)
      let contracted := Tree.contractReusable (fs.map Formula.fact) (factContextReusable fs) adjusted.tree
      exact .mk contracted.tree (fun accepted => contracted.acceptance (adjusted.acceptance accepted))
    | other => exact .mk (.rewrite e.evidence other) (fun accepted =>
        Bool.and_eq_true_iff.mpr (.intro (e.acceptance (Bool.and_eq_true_iff.mp accepted).1)
          (Bool.and_eq_true_iff.mp accepted).2))
  | other =>
    exact .mk (.rewrite e.evidence p) (fun accepted =>
      Bool.and_eq_true_iff.mpr (.intro (e.acceptance (Bool.and_eq_true_iff.mp accepted).1)
        (Bool.and_eq_true_iff.mp accepted).2))

def Tree.rewriteIntroduction {P G} {h : History S N P G} {fs g a b}
    (e : InstanceTree h fs a b) (p : Tree .full h g a) :
    ReductionResult h (fs.map Formula.fact ++ g) b (e.check && p.check) :=
  p.rewriteByHead e.head (.mk e (fun accepted => accepted))

theorem Tree.rewriteIntroductionAccepted {P G} {h : History S N P G} {fs g a b}
    (e : InstanceTree h fs a b) (p : Tree .full h g a)
    (he : e.check = true) (hp : p.check = true) :
    (p.rewriteIntroduction e).tree.check = true :=
  (p.rewriteIntroduction e).acceptance (by rw [he, hp]; rfl)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
