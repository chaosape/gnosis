import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.StructuralShape
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.OperationShape
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteCommuting

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Skeleton

def rewriteFact (n : Nat) : Skeleton -> Skeleton
  | .id => .facts (n + 1)
  | .facts k => .facts (n + k)
  | .factR r => .exchange (.swapBlocks r.width n) (.cut r (.oneL (.facts n)))
  | p => .rewrite n p

def introduce (n : Nat) (p : Skeleton) : HeadPlan -> Skeleton
  | .fact => rewriteFact n p
  | .same => weakenList (List.replicate n false) p
  | .other => .rewrite n p
  | .bang => match p with
    | .promote bs r => .promote (List.replicate n false ++ bs) (.rewrite n r)
    | _ => .rewrite n p
  | .tensor => match p with
    | .tensorR r s => contractList (List.replicate n false)
        (.exchange (.under n (.swapBlocks r.width n)) (.tensorR (.rewrite n r) (.rewrite n s)))
    | _ => .rewrite n p
  | .conj => match p with
    | .withR r s => .withR (.rewrite n r) (.rewrite n s)
    | _ => .rewrite n p
  | .plus => match p with
    | .plusR1 r => .plusR1 (.rewrite n r)
    | .plusR2 r => .plusR2 (.rewrite n r)
    | _ => .rewrite n p
  | .lolli => match p with
    | .lolliR r => contractList (List.replicate n false)
        (.lolliR (.exchange (.front (n + n)) (.rewrite n (.cut (.rewrite n .id) r))))
    | _ => .rewrite n p
  | .nabla => match p with
    | .blockR k r => .exchange (.swapBlocks k n)
        (.blockR k (.exchange (.swapBlocks n k) (.rewrite n r)))
    | _ => .rewrite n p
  | .all => match p with
    | .allR r => .allR (.rewrite n r)
    | _ => .rewrite n p
  | .ex => match p with
    | .exR r => .exR (.rewrite n r)
    | _ => .rewrite n p
  | .allPred => match p with
    | .allPredR r => .allPredR (.rewrite n r)
    | _ => .rewrite n p
  | .exPred => match p with
    | .exPredR r => .exPredR (.rewrite n r)
    | _ => .rewrite n p

end Skeleton

theorem flags_append {P G} (xs ys : Context S N P G) :
    flags (xs ++ ys) = flags xs ++ flags ys := List.map_append

theorem Tree.shape_rewritePure {P G} {h : History S N P G} {fs g a f k ok}
    (e : InstanceResult h fs a (.fact k) ok) (action : FactRewrite h.terms fs f k ok)
    (p : Tree .full h g a) (same : a = Formula.fact f) :
    (p.rewritePure e action same).tree.shape = Skeleton.rewriteFact fs.length p.shape := by
  cases p <;> try rfl
  case id =>
    cases same
    simp only [Tree.rewritePure, ReductionResult.shape_cast, Tree.shape, List.length_append,
      List.length_cons, List.length_nil, Skeleton.rewriteFact]
  case facts =>
    cases factInjective same
    simp only [Tree.rewritePure, ReductionResult.shape_cast, Tree.shape, List.length_append,
      Skeleton.rewriteFact]
  case factR =>
    cases factInjective same
    simp only [Tree.rewritePure, ReductionResult.exchange,
      Tree.shape, Permutation.route_comm, List.length_map, Skeleton.rewriteFact, Tree.shape_width]
    erw [ReductionResult.shape_cast]
    simp only [Tree.shape, List.length_append, List.length_nil, Nat.add_zero]

set_option maxHeartbeats 1200000 in
private theorem Tree.rewriteByHeadAux {P G} {h : History S N P G} {fs g a b ok x}
    (view : RewriteHead h fs ok a b) (e : InstanceResult h fs a b ok) (p : Tree .full h g x)
    (eq : x = a) :
    (Tree.rewriteByHead view e (Eq.ndrec (motive := fun j => Tree .full h g j) p eq)).tree.shape = Skeleton.introduce fs.length p.shape view.plan := by
  cases view with
  | fact action => cases eq; exact p.shape_rewritePure e action rfl
  | same =>
    cases eq
    simp only [Tree.rewriteByHead, Tree.shape_weakenReusable, flags_facts, Skeleton.introduce,
      RewriteHead.plan]
  | other => cases eq; rfl
  | _ =>
    cases p <;> try cases eq
    all_goals try rfl
    all_goals try (rename_i f _; cases f <;> cases eq)
    all_goals try (rename_i f _ _; cases f <;> cases eq)
    all_goals
      simp only [Tree.rewriteByHead, RewriteHead.plan, Skeleton.introduce, Tree.shape,
        ReductionResult.shape_cast, ReductionResult.exchange, Tree.shape_contractReusable,
        flags_append, flags_facts, Permutation.route_interleave, Permutation.route_pullFront,
        Permutation.route_swapPrefix, List.length_append, List.length_map, Tree.shape_width]

theorem Tree.shape_rewriteByHead {P G} {h : History S N P G} {fs g a b ok}
    (view : RewriteHead h fs ok a b) (e : InstanceResult h fs a b ok) (p : Tree .full h g a) :
    (p.rewriteByHead view e).tree.shape = Skeleton.introduce fs.length p.shape view.plan :=
  Tree.rewriteByHeadAux view e p rfl

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
