import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Skeleton
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Transport

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

theorem TransportResult.shape_reindex {m P G h g g' c c' a a' b b'}
    (p : TransportResult (S := S) (N := N) m (P := P) (G := G) h g c a b)
    (hg : g = g') (hc : c = c') (ha : a = a') (hb : b = b') :
    (p.reindex hg hc ha hb).tree.shape = p.tree.shape := by
  cases hg
  cases hc
  cases ha
  cases hb
  rfl

set_option maxHeartbeats 1600000 in
/-- World maps preserve the complete routing tree of an accepted certificate.
    Predicate instantiation can turn a linear assumption into a reusable one,
    but cannot change which kind of reusable assumption a promotion uses. -/
theorem Tree.shape_transport {mode P G} {h : History S N P G} {g c}
    (p : Tree mode h g c) {Q H} {k : History S N Q H} (m : WorldMap h k)
    (ok : p.check = true) : (p.transport m).tree.shape = p.shape := by
  induction p generalizing Q H with
  | id =>
    rfl
  | exchange _ p ih =>
    simp only [Tree.transport, _root_.id, TransportResult.exchange]
    simp only [Tree.shape]
    erw [Permutation.route_map]
    apply congrArg
    exact ih _ ok
  | oneR =>
    rfl
  | oneL p ih =>
    unfold Tree.transport
    apply congrArg Skeleton.oneL
    exact ih _ ok
  | tensorR p q ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [Tree.transport, _root_.id]
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    exact (congrArg (fun x => Skeleton.tensorR x (q.transport m).tree.shape) (ih m ok.1)).trans
      (congrArg (Skeleton.tensorR p.shape) (jh m ok.2))
  | tensorL p ih =>
    unfold Tree.transport
    apply congrArg Skeleton.tensorL
    exact ih _ ok
  | lolliR p ih =>
    unfold Tree.transport
    apply congrArg Skeleton.lolliR
    exact ih _ ok
  | lolliL p q ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [Tree.transport, _root_.id]
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    exact (congrArg (fun x => Skeleton.lolliL x (q.transport m).tree.shape) (ih m ok.1)).trans
      (congrArg (Skeleton.lolliL p.shape) (jh m ok.2))
  | withR p q ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [Tree.transport, _root_.id]
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    exact (congrArg (fun x => Skeleton.withR x (q.transport m).tree.shape) (ih m ok.1)).trans
      (congrArg (Skeleton.withR p.shape) (jh m ok.2))
  | withL1 p ih =>
    unfold Tree.transport
    apply congrArg Skeleton.withL1
    exact ih _ ok
  | withL2 p ih =>
    unfold Tree.transport
    apply congrArg Skeleton.withL2
    exact ih _ ok
  | plusR1 p ih =>
    unfold Tree.transport
    apply congrArg Skeleton.plusR1
    exact ih _ ok
  | plusR2 p ih =>
    unfold Tree.transport
    apply congrArg Skeleton.plusR2
    exact ih _ ok
  | plusL p q ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [Tree.transport, _root_.id]
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    exact (congrArg (fun x => Skeleton.plusL x (q.transport m).tree.shape) (ih m ok.1)).trans
      (congrArg (Skeleton.plusL p.shape) (jh m ok.2))
  | topR =>
    simp only [Tree.transport, _root_.id, TransportResult.topR, Tree.shape, mapContext, List.length_map]
  | zeroL =>
    simp only [Tree.transport, _root_.id, TransportResult.zeroL, Tree.shape, mapContext, List.length_map]
  | promote p ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [Tree.transport, _root_.id, TransportResult.weakenAcceptance, TransportResult.promote]
    simp only [Tree.shape, flags_map m _ ok.1, ih _ ok.2]
  | derelict p ih =>
    unfold Tree.transport
    apply congrArg Skeleton.derelict
    exact ih _ ok
  | weaken p ih =>
    unfold Tree.transport
    apply congrArg Skeleton.weaken
    exact ih _ ok
  | contract p ih =>
    unfold Tree.transport
    apply congrArg Skeleton.contract
    exact ih _ ok
  | allR p ih =>
    unfold Tree.transport
    apply congrArg Skeleton.allR
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    exact ih _ ok
  | allL _ p ih =>
    simp only [Tree.transport, _root_.id, TransportResult.allL]
    simp only [TransportResult.shape_reindex, Tree.shape, ih _ ok]
  | exR _ p ih =>
    unfold Tree.transport
    apply congrArg Skeleton.exR
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    exact ih _ ok
  | exL p ih =>
    simp only [Tree.transport, _root_.id]
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    apply congrArg Skeleton.exL
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    exact ih _ ok
  | allPredR p ih =>
    unfold Tree.transport
    apply congrArg Skeleton.allPredR
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    exact ih _ ok
  | allPredL _ p ih =>
    simp only [Tree.transport, _root_.id, TransportResult.allPredL]
    simp only [TransportResult.shape_reindex, Tree.shape, ih _ ok]
  | exPredR _ p ih =>
    unfold Tree.transport
    apply congrArg Skeleton.exPredR
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    exact ih _ ok
  | exPredL p ih =>
    simp only [Tree.transport, _root_.id]
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    apply congrArg Skeleton.exPredL
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    exact ih _ ok
  | blockR p ih =>
    simp only [Tree.transport, _root_.id]
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    simp only [TransportResult.blockR, Tree.shape, mapContext, List.length_map]
    apply congrArg
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    exact ih _ ok
  | blockL p ih =>
    simp only [Tree.transport, _root_.id]
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    simp only [TransportResult.blockL, Tree.shape, mapContext, List.length_map]
    apply congrArg
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    exact ih _ ok
  | cut p q ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [Tree.transport, _root_.id]
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    exact (congrArg (fun x => Skeleton.cut x (q.transport m).tree.shape) (ih m ok.1.2)).trans
      (congrArg (Skeleton.cut p.shape) (jh m ok.2))
  | factR _ p ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [Tree.transport, _root_.id, TransportResult.weakenAcceptance, TransportResult.factR]
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    apply congrArg Skeleton.factR
    exact ih _ ok.2
  | factL _ p ih =>
    simp only [Tree.transport, _root_.id]
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    apply congrArg Skeleton.factL
    exact ih _ ok
  | contractFact _ p ih =>
    simp only [Tree.transport, _root_.id]
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    apply congrArg Skeleton.contractFact
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    exact ih _ ok
  | facts _ =>
    simp only [Tree.transport, _root_.id, TransportResult.weakenAcceptance, TransportResult.facts]
    simp only [TransportResult.shape_reindex, Tree.shape, List.length_map]
  | absurdFacts _ =>
    simp only [Tree.transport, _root_.id]
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    simp only [TransportResult.weakenAcceptance, TransportResult.absurdFacts, Tree.shape, mapContext, List.length_map]
  | rewrite _ p ih =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    simp only [Tree.transport, _root_.id]
    refine (TransportResult.shape_reindex _ _ _ _ _).trans ?_
    simp only [TransportResult.weakenAcceptance, TransportResult.rewrite, Tree.shape, List.length_map]
    apply congrArg
    exact ih _ ok.2

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
