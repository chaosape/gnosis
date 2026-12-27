import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Scope
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Instances
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.TransportShape
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Reusable
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ReductionResult

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

theorem ReductionResult.shape_cast {P G} {h : History S N P G} {g d c ok}
    (r : ReductionResult h g c ok) (eq : g = d) :
    (r.castContext eq).tree.shape = r.tree.shape := by cases eq; rfl

theorem ReductionResult.shape_exchange {P G} {h : History S N P G} {g d c ok}
    (r : ReductionResult h g c ok) (perm : Permutation g d) :
    (r.exchange perm).tree.shape = .exchange perm.route r.tree.shape := rfl

namespace Skeleton

def weakenList : List Bool -> Skeleton -> Skeleton
  | [], p => p
  | true :: fs, p => .weaken (weakenList fs p)
  | false :: fs, p => .factL (weakenList fs p)

def contractList : List Bool -> Skeleton -> Skeleton
  | [], p => p
  | b :: fs, p =>
    let n := fs.length
    let adjacent := exchange (.keep (.front n)) p
    let collapsed := if b then contract adjacent else contractFact adjacent
    let behind := exchange (.under n (.swapBlocks 1 n)) (exchange (.swapBlocks 1 n) collapsed)
    .exchange (.front n) (contractList fs behind)

end Skeleton

theorem Tree.shape_weakenReusable {mode P G} {h : History S N P G} {d c}
    (g : Context S N P G) (ok : reusable g = true) (p : Tree mode h d c) :
    (Tree.weakenReusable g ok p).tree.shape = Skeleton.weakenList (flags g) p.shape := by
  induction g with
  | nil => rfl
  | cons a gs ih =>
    have legal : reusableFormula a = true /\ reusable gs = true := Bool.and_eq_true_iff.mp ok
    unfold Tree.weakenReusable
    cases reusableHead a legal.1 with
    | box b => exact congrArg Skeleton.weaken (ih legal.2)
    | fact f => cases f <;> exact congrArg Skeleton.factL (ih legal.2)

theorem Tree.shape_contractReusable {mode P G} {h : History S N P G} {d c}
    (g : Context S N P G) (ok : reusable g = true) (p : Tree mode h (g ++ (g ++ d)) c) :
    (Tree.contractReusable g ok p).tree.shape = Skeleton.contractList (flags g) p.shape := by
  induction g generalizing d with
  | nil => rfl
  | cons a gs ih =>
    have legal : reusableFormula a = true /\ reusable gs = true := Bool.and_eq_true_iff.mp ok
    unfold Tree.contractReusable
    cases a <;> try cases legal.1
    case' fixed a => cases a <;> try cases legal.1
    all_goals
      dsimp only [reusableHead]
      simp only [Tree.shape, ih, Permutation.route_pullFront, Permutation.route_left,
        Permutation.route_swapPrefix, Permutation.route, flags, List.map_cons,
        Skeleton.contractList, List.length_map, List.length_cons, List.length_nil] <;> rfl


theorem Tree.shape_enterOrdinary {mode P G} {h : History S N P G} {g c}
    (p : Tree mode h g c) (s : Ty S.arity) (ok : p.check = true) :
    (p.enterOrdinary s).tree.shape = p.shape := by
  unfold Tree.enterOrdinary
  exact (TransportResult.shape_reindex _ _ _ _ _).trans (p.shape_transport _ ok)

theorem Tree.shape_enterFresh {mode P G} {h : History S N P G} {g c}
    (p : Tree mode h g c) (s : Ty S.arity) (allowed : List.Mem s N) (ok : p.check = true) :
    (p.enterFresh s allowed).tree.shape = p.shape := by
  unfold Tree.enterFresh
  exact (TransportResult.shape_reindex _ _ _ _ _).trans (p.shape_transport _ ok)

theorem Tree.shape_enterPredicate {mode P G} {h : History S N P G} {g c}
    (p : Tree mode h g c) (K : List (Ty S.arity)) (ok : p.check = true) :
    (p.enterPredicate K).tree.shape = p.shape := by
  unfold Tree.enterPredicate
  exact (TransportResult.shape_reindex _ _ _ _ _).trans (p.shape_transport _ ok)

theorem Tree.shape_universalTermInstance {mode P G s} {h : History S N P G} {g : Context S N P G}
    {a : Formula S N P (s :: G)} (p : Tree mode (.ordinary s h) (weakenTerm s g) a)
    (t : Term S G s) (ok : p.check = true) :
    (p.universalTermInstance t).tree.shape = p.shape := by
  unfold Tree.universalTermInstance
  exact (TransportResult.shape_reindex _ _ _ _ _).trans (p.shape_transport _ ok)

theorem Tree.shape_existentialTermInstance {mode P G s} {h : History S N P G} {g : Context S N P G}
    {a : Formula S N P (s :: G)} {c : Formula S N P G}
    (p : Tree mode (.ordinary s h) (a :: weakenTerm s g)
      (c.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
    (t : Term S G s) (ok : p.check = true) :
    (p.existentialTermInstance t).tree.shape = p.shape := by
  unfold Tree.existentialTermInstance
  exact (TransportResult.shape_reindex _ _ _ _ _).trans (p.shape_transport _ ok)

theorem Tree.shape_universalPredicateInstance {mode P G K} {h : History S N P G} {g : Context S N P G}
    {a : Formula S N (K :: P) G} (p : Tree mode (.predicate K h) (weakenPredicate K g) a)
    (v : Formula S N P (K ++ G)) (ok : p.check = true) :
    (p.universalPredicateInstance v).tree.shape = p.shape := by
  unfold Tree.universalPredicateInstance
  exact (TransportResult.shape_reindex _ _ _ _ _).trans (p.shape_transport _ ok)

theorem Tree.shape_existentialPredicateInstance {mode P G K} {h : History S N P G} {g : Context S N P G}
    {a : Formula S N (K :: P) G} {c : Formula S N P G}
    (p : Tree mode (.predicate K h) (a :: weakenPredicate K g) (c.rename (fun i => .there i)))
    (v : Formula S N P (K ++ G)) (ok : p.check = true) :
    (p.existentialPredicateInstance v).tree.shape = p.shape := by
  unfold Tree.existentialPredicateInstance
  exact (TransportResult.shape_reindex _ _ _ _ _).trans (p.shape_transport _ ok)
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
