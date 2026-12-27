import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteIntroduction
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.IdentityExpansion
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Scope

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Commute rewriting across left rules without changing any linear
    occurrence. Each emitted rewrite waits for the next sweep. -/
def Tree.rewriteCommuting {P G} {h : History S N P G} {fs g a b}
    (e : InstanceTree h fs a b) (p : Tree .full h g a) :
    ReductionResult h (fs.map Formula.fact ++ g) b (e.check && p.check) := by
  match p with
  | .exchange perm p =>
    exact .mk (.exchange (perm.appendLeft (fs.map Formula.fact)) (.rewrite e p)) (fun accepted => accepted)
  | .oneL (Gamma := rest) p =>
    exact .mk (.exchange (Permutation.pullFront _ (fs.map Formula.fact) rest).reverse
      (.oneL (.rewrite e p))) (fun accepted => accepted)
  | .tensorL (Gamma := rest) (A := x) (B := y) p =>
    let body := Tree.exchange (.cons x (Permutation.pullFront y (fs.map Formula.fact) rest))
      (.exchange (Permutation.pullFront x (fs.map Formula.fact) (y :: rest)) (.rewrite e p))
    exact .mk (.exchange (Permutation.pullFront _ (fs.map Formula.fact) rest).reverse
      (.tensorL body)) (fun accepted => accepted)
  | .withL1 (Gamma := rest) (A := x) p =>
    let body := Tree.exchange (Permutation.pullFront x (fs.map Formula.fact) rest) (.rewrite e p)
    exact .mk (.exchange (Permutation.pullFront _ (fs.map Formula.fact) rest).reverse
      (.withL1 body)) (fun accepted => accepted)
  | .withL2 (Gamma := rest) (B := y) p =>
    let body := Tree.exchange (Permutation.pullFront y (fs.map Formula.fact) rest) (.rewrite e p)
    exact .mk (.exchange (Permutation.pullFront _ (fs.map Formula.fact) rest).reverse
      (.withL2 body)) (fun accepted => accepted)
  | .derelict (Gamma := rest) (A := x) p =>
    let body := Tree.exchange (Permutation.pullFront x (fs.map Formula.fact) rest) (.rewrite e p)
    exact .mk (.exchange (Permutation.pullFront _ (fs.map Formula.fact) rest).reverse
      (.derelict body)) (fun accepted => accepted)
  | .weaken (Gamma := rest) p =>
    exact .mk (.exchange (Permutation.pullFront _ (fs.map Formula.fact) rest).reverse
      (.weaken (.rewrite e p))) (fun accepted => accepted)
  | .contract (Gamma := rest) (A := x) p =>
    let body := Tree.exchange (.cons (.bang x) (Permutation.pullFront (.bang x) (fs.map Formula.fact) rest))
      (.exchange (Permutation.pullFront (.bang x) (fs.map Formula.fact) (.bang x :: rest)) (.rewrite e p))
    exact .mk (.exchange (Permutation.pullFront _ (fs.map Formula.fact) rest).reverse
      (.contract body)) (fun accepted => accepted)
  | .factL (g := rest) f p =>
    exact .mk (.exchange (Permutation.pullFront _ (fs.map Formula.fact) rest).reverse
      (.factL f (.rewrite e p))) (fun accepted => accepted)
  | .contractFact (g := rest) f p =>
    let body := Tree.exchange (.cons (.fact f) (Permutation.pullFront (.fact f) (fs.map Formula.fact) rest))
      (.exchange (Permutation.pullFront (.fact f) (fs.map Formula.fact) (.fact f :: rest)) (.rewrite e p))
    exact .mk (.exchange (Permutation.pullFront _ (fs.map Formula.fact) rest).reverse
      (.contractFact f body)) (fun accepted => accepted)
  | .allL (g := rest) (a := body) t p =>
    let child := Tree.exchange (Permutation.pullFront (body.instantiateTerm t) (fs.map Formula.fact) rest) (.rewrite e p)
    exact .mk (.exchange (Permutation.pullFront _ (fs.map Formula.fact) rest).reverse
      (.allL t child)) (fun accepted => accepted)
  | .allPredL (g := rest) (a := body) value p =>
    let child := Tree.exchange (Permutation.pullFront (body.instantiatePredicate value) (fs.map Formula.fact) rest) (.rewrite e p)
    exact .mk (.exchange (Permutation.pullFront _ (fs.map Formula.fact) rest).reverse
      (.allPredL value child)) (fun accepted => accepted)
  | .plusL (Gamma := rest) (A := x) (B := y) p q =>
    let left := Tree.exchange (Permutation.pullFront x (fs.map Formula.fact) rest) (.rewrite e p)
    let right := Tree.exchange (Permutation.pullFront y (fs.map Formula.fact) rest) (.rewrite e q)
    exact .mk (.exchange (Permutation.pullFront _ (fs.map Formula.fact) rest).reverse
      (.plusL left right)) (by
        simp only [left, right, Tree.check, Bool.and_eq_true]
        exact fun accepted => .intro (.intro accepted.1 accepted.2.1) (.intro accepted.1 accepted.2.2))
  | .lolliL (Gamma := left) (Delta := right) (A := x) (B := y) p q =>
    let body := Tree.exchange (Permutation.pullFront y (fs.map Formula.fact) right) (.rewrite e q)
    have result : ReductionResult h ((.lolli x y :: left) ++ (fs.map Formula.fact ++ right)) b
        (e.check && (p.check && q.check)) := .mk (.lolliL p body) (by
      simp only [body, Tree.check, Bool.and_eq_true]
      exact fun accepted => .intro accepted.2.1 (.intro accepted.1 accepted.2.2))
    exact result.exchange (Permutation.swapPrefix _ (fs.map Formula.fact) right)
  | .exL (s := s) (g := resources) (a := body) child =>
    have lifted := e.world (.dropOrdinary h s)
    simp only [WorldMap.apply, WorldMap.terms, WorldMap.predicates] at lifted
    rw [Formula.replaceIdentity, Formula.replaceIdentity] at lifted
    have result : ReductionResult (.ordinary s h)
        ((fs.map (Equational.Fact.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))).map Formula.fact ++
          (body :: weakenTerm s resources))
        (b.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)) (e.check && child.check) :=
      .mk (.rewrite lifted.val child) (fun accepted => Bool.and_eq_true_iff.mpr
        (.intro (lifted.property (Bool.and_eq_true_iff.mp accepted).1) (Bool.and_eq_true_iff.mp accepted).2))
    let routed := result.exchange (Permutation.pullFront body _ (weakenTerm s resources))
    let adjusted := routed.castContext (show _ = body :: weakenTerm s (fs.map Formula.fact ++ resources) from by
      simp only [weakenTerm, List.map_append, List.map_map, Function.comp_def, Formula.factSubstitute, List.cons_append])
    have closed : ReductionResult h (.ex s body :: (fs.map Formula.fact ++ resources)) b (e.check && child.check) :=
      .mk (.exL adjusted.tree) adjusted.acceptance
    exact closed.exchange (Permutation.pullFront _ (fs.map Formula.fact) resources).reverse
  | .exPredL (K := K) (g := resources) (a := body) child =>
    have lifted := e.world (.dropPredicate h K)
    rw [dropPredicateApply, dropPredicateApply] at lifted
    have context : fs.map (Equational.Fact.substitute (WorldMap.dropPredicate h K).terms) = fs :=
      List.map_id'' (fun f => f.substituteIdentity) fs
    rw [context] at lifted
    have result : ReductionResult (.predicate K h)
        (fs.map Formula.fact ++ (body :: weakenPredicate K resources))
        (b.rename (fun i => .there i)) (e.check && child.check) :=
      .mk (.rewrite lifted.val child) (fun accepted => Bool.and_eq_true_iff.mpr
        (.intro (lifted.property (Bool.and_eq_true_iff.mp accepted).1) (Bool.and_eq_true_iff.mp accepted).2))
    let routed := result.exchange (Permutation.pullFront body _ (weakenPredicate K resources))
    let adjusted := routed.castContext (show _ = body :: weakenPredicate K (fs.map Formula.fact ++ resources) from by
      simp only [weakenPredicate, List.map_append, List.map_map, Function.comp_def, Formula.factRename, List.cons_append])
    have closed : ReductionResult h (.exPred K body :: (fs.map Formula.fact ++ resources)) b (e.check && child.check) :=
      .mk (.exPredL adjusted.tree) adjusted.acceptance
    exact closed.exchange (Permutation.pullFront _ (fs.map Formula.fact) resources).reverse
  | .blockL (s := s) (allowed := allowed) (g := resources) (bodies := bodies) child =>
    have lifted := e.world (.dropFresh h s allowed)
    simp only [WorldMap.apply, WorldMap.terms, WorldMap.predicates] at lifted
    rw [Formula.replaceIdentity, Formula.replaceIdentity] at lifted
    have result : ReductionResult (.fresh s allowed h)
        ((fs.map (Equational.Fact.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))).map Formula.fact ++
          (bodies ++ weakenTerm s resources))
        (b.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)) (e.check && child.check) :=
      .mk (.rewrite lifted.val child) (fun accepted => Bool.and_eq_true_iff.mpr
        (.intro (lifted.property (Bool.and_eq_true_iff.mp accepted).1) (Bool.and_eq_true_iff.mp accepted).2))
    let routed := result.exchange (Permutation.swapPrefix _ bodies (weakenTerm s resources))
    let adjusted := routed.castContext (show _ = bodies ++ weakenTerm s (fs.map Formula.fact ++ resources) from by
      simp only [weakenTerm, List.map_append, List.map_map, Function.comp_def, Formula.factSubstitute])
    have closed : ReductionResult h (bodies.map (.nabla s allowed) ++ (fs.map Formula.fact ++ resources)) b
        (e.check && child.check) := .mk (.blockL adjusted.tree) adjusted.acceptance
    exact closed.exchange (Permutation.swapPrefix _ (fs.map Formula.fact) resources)
  | .zeroL (Gamma := rest) =>
    let result := Tree.weakenReusable (fs.map Formula.fact) (factContextReusable fs) (Tree.zeroL (m := .full) (g := h) (Gamma := rest) (C := b))
    exact .mk result.tree (fun _ => result.acceptance rfl)
  | .absurdFacts (g := rest) evidence =>
    let result := Tree.weakenReusable (fs.map Formula.fact) (factContextReusable fs) (Tree.absurdFacts (m := .full) (g := rest) (c := b) evidence)
    exact .mk result.tree (fun accepted => result.acceptance (Bool.and_eq_true_iff.mp accepted).2)
  | other => exact other.rewriteIntroduction e

/-- Expose the producer demanded by a cut. Expand a directly hidden identity,
    or descend through nested rewriting before exposing the outer rewrite.
    Without the nested case, two rewrites above an introduction can self-loop.
    Arbitrary identities elsewhere are not expanded. -/
def Tree.rewriteStep {P G} {h : History S N P G} {fs g a b}
    (e : InstanceTree h fs a b) (p : Tree .full h g a) :
    ReductionResult h (fs.map Formula.fact ++ g) b (e.check && p.check) := by
  match p with
  | .id =>
    let expanded := Tree.expandIdentity h a
    let result := expanded.tree.rewriteCommuting e
    exact .mk result.tree (fun accepted => result.acceptance
      (Bool.and_eq_true_iff.mpr (.intro (Bool.and_eq_true_iff.mp accepted).1 (expanded.acceptance rfl))))
  | .rewrite inner child =>
    let exposed := child.rewriteStep inner
    exact .mk (.rewrite e exposed.tree) (by
      intro accepted
      have pair := Bool.and_eq_true_iff.mp accepted
      exact Bool.and_eq_true_iff.mpr (.intro pair.1 (exposed.acceptance pair.2)))
  | other => exact other.rewriteCommuting e
termination_by structural p

theorem Tree.rewriteStepAccepted {P G} {h : History S N P G} {fs g a b}
    (e : InstanceTree h fs a b) (p : Tree .full h g a)
    (he : e.check = true) (hp : p.check = true) :
    (p.rewriteStep e).tree.check = true :=
  (p.rewriteStep e).acceptance (by rw [he, hp]; rfl)

theorem Tree.rewriteCommutingAccepted {P G} {h : History S N P G} {fs g a b}
    (e : InstanceTree h fs a b) (p : Tree .full h g a)
    (he : e.check = true) (hp : p.check = true) :
    (p.rewriteCommuting e).tree.check = true :=
  (p.rewriteCommuting e).acceptance (by rw [he, hp]; rfl)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
