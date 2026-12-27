import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.OperationShape
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Transport

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- An evidence-independent discriminator for the 37 certificate
    constructors. It is deliberately not an encoding of proof witnesses. -/
def Tree.operator {S : Signature} {N : List (Ty S.arity)} {m P G}
    {h : History S N P G} {g : Context S N P G} {c : Formula S N P G} :
    Tree m h g c -> Nat
  | .id => 0
  | .exchange _ _ => 1
  | .oneR => 2
  | .oneL _ => 3
  | .tensorR _ _ => 4
  | .tensorL _ => 5
  | .lolliR _ => 6
  | .lolliL _ _ => 7
  | .withR _ _ => 8
  | .withL1 _ => 9
  | .withL2 _ => 10
  | .plusR1 _ => 11
  | .plusR2 _ => 12
  | .plusL _ _ => 13
  | .topR => 14
  | .zeroL => 15
  | .promote _ => 16
  | .derelict _ => 17
  | .weaken _ => 18
  | .contract _ => 19
  | .allR _ => 20
  | .allL _ _ => 21
  | .exR _ _ => 22
  | .exL _ => 23
  | .allPredR _ => 24
  | .allPredL _ _ => 25
  | .exPredR _ _ => 26
  | .exPredL _ => 27
  | .blockR _ => 28
  | .blockL _ => 29
  | .cut _ _ => 30
  | .factR _ _ => 31
  | .factL _ _ => 32
  | .contractFact _ _ => 33
  | .facts _ => 34
  | .absurdFacts _ => 35
  | .rewrite _ _ => 36

theorem TransportResult.tree_operator_reindex {m} {P G h g g' c c' a a' b b'}
    (r : TransportResult (S := S) (N := N) m (P := P) (G := G) h g c a b)
    (hg : g = g') (hc : c = c') (ha : a = a') (hb : b = b') :
    Tree.operator (r.reindex hg hc ha hb).tree = Tree.operator r.tree := by
  cases hg
  cases hc
  cases ha
  cases hb
  cases r with
  | mk tree acceptance cutEq =>
    cases tree <;> rfl

theorem TransportResult.tree_controlHead_reindex {m} {P G h g g' c c' a a' b b'}
    (r : TransportResult (S := S) (N := N) m (P := P) (G := G) h g c a b)
    (hg : g = g') (hc : c = c') (ha : a = a') (hb : b = b') :
    (r.reindex hg hc ha hb).tree.controlHead =
      match r.tree.controlHead with
      | none => none
      | some _ => some (formulaHeadPlan c') := by
  cases hg
  cases hc
  cases ha
  cases hb
  cases r with
  | mk tree acceptance cutEq =>
    cases tree <;> rfl

set_option maxHeartbeats 1000000 in
/-- World transport preserves the outer certificate rule, including all
    history, quantifier, pure-fact and rewrite rules. This is only a root
    observation; it does not identify transported proof witnesses. -/
theorem Tree.operator_transport {m P Q G H} {h : History S N P G}
    {k : History S N Q H} {g c} (p : Tree m h g c) (map : WorldMap h k) :
    (p.transport map).tree.operator = p.operator := by
  cases p with
  | id =>
    simp only [Tree.transport]
    change Tree.operator (Tree.id) = 0
    rfl
  | exchange perm p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.exchange _ _) = 1
    rfl
  | oneR =>
    simp only [Tree.transport]
    change Tree.operator (Tree.oneR) = 2
    rfl
  | oneL p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.oneL _) = 3
    rfl
  | tensorR p q =>
    rw [Tree.transport.eq_16]
    dsimp only
    exact Eq.trans (TransportResult.tree_operator_reindex _ _ _ _ _) rfl
  | tensorL p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.tensorL _) = 5
    rfl
  | lolliR p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.lolliR _) = 6
    rfl
  | lolliL p q =>
    rw [Tree.transport.eq_17]
    dsimp only
    exact Eq.trans (TransportResult.tree_operator_reindex _ _ _ _ _) rfl
  | withR p q =>
    rw [Tree.transport.eq_18]
    dsimp only
    exact Eq.trans (TransportResult.tree_operator_reindex _ _ _ _ _) rfl
  | withL1 p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.withL1 _) = 9
    rfl
  | withL2 p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.withL2 _) = 10
    rfl
  | plusR1 p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.plusR1 _) = 11
    rfl
  | plusR2 p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.plusR2 _) = 12
    rfl
  | plusL p q =>
    rw [Tree.transport.eq_19]
    dsimp only
    exact Eq.trans (TransportResult.tree_operator_reindex _ _ _ _ _) rfl
  | topR =>
    simp only [Tree.transport]
    change Tree.operator (Tree.topR) = 14
    rfl
  | zeroL =>
    simp only [Tree.transport]
    change Tree.operator (Tree.zeroL) = 15
    rfl
  | promote p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.promote _) = 16
    rfl
  | derelict p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.derelict _) = 17
    rfl
  | weaken p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.weaken _) = 18
    rfl
  | contract p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.contract _) = 19
    rfl
  | allR p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.allR _) = 20
    rfl
  | allL t p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.allL _ _) = 21
    rfl
  | exR t p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.exR _ _) = 22
    rfl
  | exL p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.exL _) = 23
    rfl
  | allPredR p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.allPredR _) = 24
    rfl
  | allPredL value p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.allPredL _ _) = 25
    rfl
  | exPredR value p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.exPredR _ _) = 26
    rfl
  | exPredL p =>
    simp only [Tree.transport]
    change Tree.operator (Tree.exPredL _) = 27
    rfl
  | blockR p =>
    rw [Tree.transport.eq_30]
    dsimp only
    exact Eq.trans (TransportResult.tree_operator_reindex _ _ _ _ _) rfl
  | blockL p =>
    rw [Tree.transport.eq_31]
    dsimp only
    exact Eq.trans (TransportResult.tree_operator_reindex _ _ _ _ _) rfl
  | cut p q =>
    rw [Tree.transport.eq_20]
    dsimp only
    exact Eq.trans (TransportResult.tree_operator_reindex _ _ _ _ _) rfl
  | factR f p =>
    rw [Tree.transport.eq_32]
    dsimp only
    exact Eq.trans (TransportResult.tree_operator_reindex _ _ _ _ _) rfl
  | factL f p =>
    rw [Tree.transport.eq_33]
    dsimp only
    exact Eq.trans (TransportResult.tree_operator_reindex _ _ _ _ _) rfl
  | contractFact f p =>
    rw [Tree.transport.eq_34]
    dsimp only
    exact Eq.trans (TransportResult.tree_operator_reindex _ _ _ _ _) rfl
  | facts f =>
    rw [Tree.transport.eq_35]
    dsimp only
    exact Eq.trans (TransportResult.tree_operator_reindex _ _ _ _ _) rfl
  | absurdFacts f =>
    rw [Tree.transport.eq_36]
    dsimp only
    exact Eq.trans (TransportResult.tree_operator_reindex _ _ _ _ _) rfl
  | rewrite e p =>
    rw [Tree.transport.eq_37]
    dsimp only
    exact Eq.trans (TransportResult.tree_operator_reindex _ _ _ _ _) rfl

/-- Predicate replacement can expose a new outer connective. Therefore the
    transported rewrite control is the head of the transported conclusion,
    rather than the literal plan stored at the source. Non-rewrite roots
    remain non-rewrite roots. -/
theorem Tree.controlHead_transport {m P Q G H} {h : History S N P G}
    {k : History S N Q H} {g c} (p : Tree m h g c) (map : WorldMap h k) :
    (p.transport map).tree.controlHead =
      match p.controlHead with
      | none => none
      | some _ => some (formulaHeadPlan (map.apply c)) := by
  cases p with
  | id => rfl
  | exchange perm p =>
      simp only [Tree.transport, TransportResult.exchange]
      change Tree.controlHead (Tree.exchange _ _) = none
      rfl
  | oneR => rfl
  | oneL p =>
      simp only [Tree.transport, TransportResult.oneL]
      change Tree.controlHead (Tree.oneL _) = none
      rfl
  | tensorR p q =>
    rw [Tree.transport.eq_16]
    dsimp only
    exact Eq.trans (TransportResult.tree_controlHead_reindex _ _ _ _ _) rfl
  | tensorL p =>
      simp only [Tree.transport, TransportResult.tensorL]
      change Tree.controlHead (Tree.tensorL _) = none
      rfl
  | lolliR p =>
      simp only [Tree.transport, TransportResult.lolliR]
      change Tree.controlHead (Tree.lolliR _) = none
      rfl
  | lolliL p q =>
    rw [Tree.transport.eq_17]
    dsimp only
    exact Eq.trans (TransportResult.tree_controlHead_reindex _ _ _ _ _) rfl
  | withR p q =>
    rw [Tree.transport.eq_18]
    dsimp only
    exact Eq.trans (TransportResult.tree_controlHead_reindex _ _ _ _ _) rfl
  | withL1 p =>
      simp only [Tree.transport, TransportResult.withL1]
      change Tree.controlHead (Tree.withL1 _) = none
      rfl
  | withL2 p =>
      simp only [Tree.transport, TransportResult.withL2]
      change Tree.controlHead (Tree.withL2 _) = none
      rfl
  | plusR1 p =>
      simp only [Tree.transport, TransportResult.plusR1]
      change Tree.controlHead (Tree.plusR1 _) = none
      rfl
  | plusR2 p =>
      simp only [Tree.transport, TransportResult.plusR2]
      change Tree.controlHead (Tree.plusR2 _) = none
      rfl
  | plusL p q =>
    rw [Tree.transport.eq_19]
    dsimp only
    exact Eq.trans (TransportResult.tree_controlHead_reindex _ _ _ _ _) rfl
  | topR => rfl
  | zeroL => rfl
  | promote p =>
      simp only [Tree.transport]
      change Tree.controlHead (Tree.promote _) = none
      rfl
  | derelict p =>
      simp only [Tree.transport, TransportResult.derelict]
      change Tree.controlHead (Tree.derelict _) = none
      rfl
  | weaken p =>
      simp only [Tree.transport, TransportResult.weaken]
      change Tree.controlHead (Tree.weaken _) = none
      rfl
  | contract p =>
      simp only [Tree.transport, TransportResult.contract]
      change Tree.controlHead (Tree.contract _) = none
      rfl
  | allR p =>
      simp only [Tree.transport, TransportResult.allR]
      change Tree.controlHead (Tree.allR _) = none
      rfl
  | allL t p =>
      simp only [Tree.transport, TransportResult.allL]
      change Tree.controlHead (Tree.allL _ _) = none
      rfl
  | exR t p =>
      simp only [Tree.transport, TransportResult.exR]
      change Tree.controlHead (Tree.exR _ _) = none
      rfl
  | exL p =>
      simp only [Tree.transport, TransportResult.exL]
      change Tree.controlHead (Tree.exL _) = none
      rfl
  | allPredR p =>
      simp only [Tree.transport, TransportResult.allPredR]
      change Tree.controlHead (Tree.allPredR _) = none
      rfl
  | allPredL value p =>
      simp only [Tree.transport, TransportResult.allPredL]
      change Tree.controlHead (Tree.allPredL _ _) = none
      rfl
  | exPredR value p =>
      simp only [Tree.transport, TransportResult.exPredR]
      change Tree.controlHead (Tree.exPredR _ _) = none
      rfl
  | exPredL p =>
      simp only [Tree.transport, TransportResult.exPredL]
      change Tree.controlHead (Tree.exPredL _) = none
      rfl
  | blockR p =>
    rw [Tree.transport.eq_30]
    dsimp only
    exact Eq.trans (TransportResult.tree_controlHead_reindex _ _ _ _ _) rfl
  | blockL p =>
    rw [Tree.transport.eq_31]
    dsimp only
    exact Eq.trans (TransportResult.tree_controlHead_reindex _ _ _ _ _) rfl
  | cut p q =>
    rw [Tree.transport.eq_20]
    dsimp only
    exact Eq.trans (TransportResult.tree_controlHead_reindex _ _ _ _ _) rfl
  | factR f p =>
    rw [Tree.transport.eq_32]
    dsimp only
    exact Eq.trans (TransportResult.tree_controlHead_reindex _ _ _ _ _) rfl
  | factL f p =>
    rw [Tree.transport.eq_33]
    dsimp only
    exact Eq.trans (TransportResult.tree_controlHead_reindex _ _ _ _ _) rfl
  | contractFact f p =>
    rw [Tree.transport.eq_34]
    dsimp only
    exact Eq.trans (TransportResult.tree_controlHead_reindex _ _ _ _ _) rfl
  | facts f =>
    rw [Tree.transport.eq_35]
    dsimp only
    exact Eq.trans (TransportResult.tree_controlHead_reindex _ _ _ _ _) rfl
  | absurdFacts f =>
    rw [Tree.transport.eq_36]
    dsimp only
    exact Eq.trans (TransportResult.tree_controlHead_reindex _ _ _ _ _) rfl
  | rewrite e p =>
    rw [Tree.transport.eq_37]
    dsimp only
    exact Eq.trans (TransportResult.tree_controlHead_reindex _ _ _ _ _) rfl

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
