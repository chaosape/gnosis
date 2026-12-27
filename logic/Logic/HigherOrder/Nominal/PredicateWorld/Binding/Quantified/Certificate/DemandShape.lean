import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Demand
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteShape

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Routing a rewrite across a left rule keeps a single copy of its
    evidence prefix. Right rules use the demand at this cut only. -/
def Skeleton.commute (d : Demand) (n : Nat) (t : Skeleton) : Skeleton :=
  match t with
  | .exchange r p => .exchange (.under n r) (.rewrite n p)
  | .oneL p => .exchange (.reverse (.front n))
      (.oneL (.rewrite n p))
  | .tensorL p => .exchange (.reverse (.front n))
      (.tensorL (.exchange (.keep (.front n)) (.exchange (.front n) (.rewrite n p))))
  | .withL1 p => .exchange (.reverse (.front n))
      (.withL1 (.exchange (.front n) (.rewrite n p)))
  | .withL2 p => .exchange (.reverse (.front n))
      (.withL2 (.exchange (.front n) (.rewrite n p)))
  | .derelict p => .exchange (.reverse (.front n))
      (.derelict (.exchange (.front n) (.rewrite n p)))
  | .weaken p => .exchange (.reverse (.front n))
      (.weaken (.rewrite n p))
  | .contract p => .exchange (.reverse (.front n))
      (.contract (.exchange (.keep (.front n)) (.exchange (.front n) (.rewrite n p))))
  | .factL p => .exchange (.reverse (.front n))
      (.factL (.rewrite n p))
  | .contractFact p => .exchange (.reverse (.front n))
      (.contractFact (.exchange (.keep (.front n)) (.exchange (.front n) (.rewrite n p))))
  | .allL p => .exchange (.reverse (.front n))
      (.allL (.exchange (.front n) (.rewrite n p)))
  | .allPredL p => .exchange (.reverse (.front n))
      (.allPredL (.exchange (.front n) (.rewrite n p)))
  | .exL p => .exchange (.reverse (.front n))
      (.exL (.exchange (.front n) (.rewrite n p)))
  | .exPredL p => .exchange (.reverse (.front n))
      (.exPredL (.exchange (.front n) (.rewrite n p)))
  | .plusL p q => .exchange (.reverse (.front n))
      (.plusL (.exchange (.front n) (.rewrite n p)) (.exchange (.front n) (.rewrite n q)))
  | .lolliL p q => .exchange (.swapBlocks (p.width + 1) n)
      (.lolliL p (.exchange (.front n) (.rewrite n q)))
  | .blockL k p => .exchange (.swapBlocks k n)
      (.blockL k (.exchange (.swapBlocks n k) (.rewrite n p)))
  | .zeroL _ | .absurdFacts _ _ => weakenList (List.replicate n false) t
  | _ => introduce n t d.plan

def Skeleton.expose (d : Demand) (n : Nat) : Skeleton -> Skeleton
  | .id => commute d n d.expansion
  | .rewrite k p => .rewrite n (expose d k p)
  | p => commute d n p

variable {P G} {h : History S N P G} {fs g a b}

theorem Tree.shape_rewriteIntroduction (e : InstanceTree h fs a b) (p : Tree .full h g a) :
    (p.rewriteIntroduction e).tree.shape = Skeleton.introduce fs.length p.shape (demand a).plan := by
  rw [e.demand_eq, demand_plan, <- e.head_plan]
  exact Tree.shape_rewriteByHead e.head (.mk e (fun ok => ok)) p


set_option maxHeartbeats 900000 in
theorem Tree.shape_rewriteCommuting (e : InstanceTree h fs a b) (p : Tree .full h g a) :
    (p.rewriteCommuting e).tree.shape = Skeleton.commute (demand a) fs.length p.shape := by
  cases p <;>
    simp only [Tree.rewriteCommuting.eq_def, Tree.shape_rewriteIntroduction, Tree.shape, Skeleton.commute.eq_def,
      Tree.shape_weakenReusable, flags_facts, ReductionResult.shape_cast, ReductionResult.exchange,
      Permutation.route_left, Permutation.route_reverse, Permutation.route_pullFront,
      Permutation.route_swapPrefix, Permutation.route, List.length_cons, List.length_map,
      Tree.shape_width]

theorem Tree.shape_rewriteStep {fs g a b} (e : InstanceTree h fs a b) (p : Tree .full h g a) :
    (p.rewriteStep e).tree.shape = Skeleton.expose (demand b) fs.length p.shape := by
  rw [<- e.demand_eq]
  induction p with
  | id =>
    change ((Tree.expandIdentity _ _).tree.rewriteCommuting e).tree.shape = _
    rw [Tree.shape_rewriteCommuting, Tree.shape_expand]
    rfl
  | rewrite inner child ih =>
    have recEq := ih inner
    rw [inner.demand_eq] at recEq
    exact congrArg (Skeleton.rewrite fs.length) recEq
  | _ =>
    exact Tree.shape_rewriteCommuting e _

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
