import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.DemandShape
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Producer

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Skeleton

def principal (p q : Skeleton) : Skeleton :=
  match p, q with
  | .id, q => q
  | .oneR, .oneL q => q
  | .tensorR p q, .tensorL r =>
    .cut p (.exchange (.front q.width) (.cut q (.exchange .swap r)))
  | .lolliR p, .lolliL q r =>
    .exchange (.swapBlocks q.width (p.width - 1)) (.cut (.cut q p) r)
  | .withR p _, .withL1 q | .withR _ p, .withL2 q
  | .plusR1 p, .plusL q _ | .plusR2 p, .plusL _ q
  | .allR p, .allL q | .allPredR p, .allPredL q
  | .exR p, .exL q | .exPredR p, .exPredL q
  | .promote _ p, .derelict q => .cut p q
  | .promote bs _, .weaken q => weakenList bs q
  | .promote bs _, .contract q =>
    contractList bs (.cut p (.exchange (.front bs.length) (.cut p q)))
  | _, _ => .cut p q

def produce (d : Demand) (t q : Skeleton) : Skeleton :=
  match t with
  | .exchange r p => .exchange r (.cut p q)
  | .oneL p => .oneL (.cut p q)
  | .tensorL p => .tensorL (.cut p q)
  | .withL1 p => .withL1 (.cut p q)
  | .withL2 p => .withL2 (.cut p q)
  | .derelict p => .derelict (.cut p q)
  | .weaken p => .weaken (.cut p q)
  | .contract p => .contract (.cut p q)
  | .allL p => .allL (.cut p q)
  | .allPredL p => .allPredL (.cut p q)
  | .factL p => .factL (.cut p q)
  | .contractFact p => .contractFact (.cut p q)
  | .exL p => .exL (.cut p q)
  | .exPredL p => .exPredL (.cut p q)
  | .plusL p r => .plusL (.cut p q) (.cut r q)
  | .lolliL p r => .lolliL p (.cut r q)
  | .blockL n p => .blockL n (.cut p q)
  | .rewrite n p => .cut (expose d n p) q
  | .zeroL n => .zeroL (n + (q.width - 1))
  | .absurdFacts n k => .absurdFacts n (k + (q.width - 1))
  | .factR r => .cut r (.oneL (.cut (.facts 0) q))
  | _ => principal t q

end Skeleton

variable {P G} {h : History S N P G}

/-- Consumer forms delegated to the producer. In particular a bare
    identity is handled before delegation. -/
inductive AtHead {P G} {h : History S N P G} :
    {a : Formula S N P G} -> {d : Context S N P G} -> {c : Formula S N P G} ->
    Tree .full h (a :: d) c -> Prop where
  | exchange {a d c g} (r : Permutation g (a :: d)) (p : Tree .full h g c) :
      AtHead (.exchange r p)
  | oneL {d c} (q : Tree .full h d c) : AtHead (.oneL q)
  | zeroL {d c} : AtHead (h := h) (d := d) (c := c) .zeroL
  | tensorL {a b d c} (q : Tree .full h (a :: b :: d) c) : AtHead (.tensorL q)
  | lolliL {a b g d c} (q : Tree .full h g a) (r : Tree .full h (b :: d) c) : AtHead (.lolliL q r)
  | withL1 {a b d c} (q : Tree .full h (a :: d) c) : AtHead (.withL1 (B := b) q)
  | withL2 {a b d c} (q : Tree .full h (b :: d) c) : AtHead (.withL2 (A := a) q)
  | plusL {a b d c} (q : Tree .full h (a :: d) c) (r : Tree .full h (b :: d) c) : AtHead (.plusL q r)
  | derelict {a d c} (q : Tree .full h (a :: d) c) : AtHead (.derelict q)
  | weaken {a d c} (q : Tree .full h d c) : AtHead (.weaken (A := a) q)
  | contract {a d c} (q : Tree .full h (.bang a :: .bang a :: d) c) : AtHead (.contract q)
  | allL {s d c} {a : Formula S N P (s :: G)} (v : Term S G s)
      (q : Tree .full h (a.instantiateTerm v :: d) c) : AtHead (.allL (a := a) v q)
  | allPredL {K d c} {a : Formula S N (K :: P) G} (v : Formula S N P (K ++ G))
      (q : Tree .full h (a.instantiatePredicate v :: d) c) : AtHead (.allPredL (a := a) v q)
  | exL {s d c a} (q : Tree .full (.ordinary s h) (a :: weakenTerm s d)
      (Formula.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s) c)) :
      AtHead (d := d) (c := c) (.exL q)
  | exPredL {K d c a} (q : Tree .full (.predicate K h) (a :: weakenPredicate K d)
      (Formula.rename (fun i => .there i) c)) : AtHead (d := d) (c := c) (.exPredL q)
  | contractEq {s d c} {t u : Term S G s} (q : Tree .full h
      (.fact (.equal t u) :: .fact (.equal t u) :: d) c) : AtHead (.contractFact (.equal t u) q)
  | contractFresh {s t d c} {allowed : List.Mem s N} {n : Term S G s} {v : Term S G t}
      (q : Tree .full h (.fact (.fresh allowed n v) :: .fact (.fresh allowed n v) :: d) c) :
      AtHead (.contractFact (.fresh allowed n v) q)

theorem AtHead.contractFact {d c} (f : Equational.Fact S N G)
    (q : Tree .full h (.fact f :: .fact f :: d) c) : AtHead (.contractFact f q) := by
  cases f
  exact .contractEq q
  exact .contractFresh q

theorem Tree.shape_castVal {g g' c} {ok : Bool}
    (p : {t : Tree .full h g c // ok = true -> t.check = true}) (eq : g = g') :
    (Eq.ndrec (motive := fun d => {t : Tree .full h d c // ok = true -> t.check = true})
      p eq).val.shape = p.val.shape := by cases eq; rfl

set_option maxHeartbeats 1800000 in
theorem Tree.shape_producerCut {g d a c} (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (hp : p.check = true) (hq : q.check = true) (free : p.hasCut = false) (head : AtHead q) :
    (p.producerCut q).tree.shape = Skeleton.produce (demand a) p.shape q.shape := by
  cases p <;> try rfl
  case cut => cases free
  case zeroL =>
    rename_i tail
    change Skeleton.zeroL (tail ++ d).length = Skeleton.zeroL (tail.length + (q.shape.width - 1))
    rw [List.length_append, Tree.shape_width, List.length_cons, Nat.add_sub_cancel]
  case facts => rename_i f _; cases f <;> cases head <;> rfl
  case promote p =>
    have legal := (Bool.and_eq_true_iff.mp hp).1
    cases head <;> try rfl
    all_goals
      simp (disch := assumption) only [Tree.producerCut.eq_def, Tree.producerBase.eq_def, Tree.reduceRoot.eq_def,
        Tree.reducePromotion.eq_def, legal, dite_true, Tree.shape, Skeleton.produce.eq_def,
        Skeleton.principal.eq_def, Tree.shape_contractReusable, Tree.shape_weakenReusable,
        Permutation.route_pullFront, flags, List.length_map]
  case exL | exPredL | blockL =>
    simp (disch := assumption) only [Tree.producerCut.eq_def, ReductionResult.shape_cast, Tree.shape,
      Skeleton.produce.eq_def]
    all_goals first
      | erw [Tree.shape_enterOrdinary q _ hq]
      | erw [Tree.shape_enterPredicate q _ hq]
      | erw [Tree.shape_enterFresh q _ _ hq]
  all_goals
    first
    | solve
      | simp (disch := assumption) only [Tree.producerCut.eq_def, _root_.id, ReductionResult.shape_cast, Tree.shape,
          Skeleton.produce.eq_def, Permutation.route_right, Tree.shape_width, List.length_cons,
          List.length_append, Nat.add_sub_cancel, Tree.shape_rewriteStep]
    | cases head <;> try rfl
  case tensorR.tensorL =>
    refine (Tree.shape_castVal _ _).trans ?_
    simp only [Tree.shape, Skeleton.produce.eq_def, Skeleton.principal.eq_def, Permutation.route_pullFront,
      Permutation.route, Tree.shape_width]
  case lolliR.lolliL =>
    refine (Tree.shape_castVal _ _).trans ?_
    simp only [Tree.shape, Skeleton.produce.eq_def, Skeleton.principal.eq_def, Permutation.route_right,
      Permutation.route_comm, Tree.shape_width, List.length_cons, Nat.add_sub_cancel]
  case allR.allL => exact congrArg (fun t => Skeleton.cut t _) (Tree.shape_universalTermInstance _ _ hp)
  case allPredR.allPredL => exact congrArg (fun t => Skeleton.cut t _) (Tree.shape_universalPredicateInstance _ _ hp)
  case exR.exL => exact congrArg (Skeleton.cut _) (Tree.shape_existentialTermInstance _ _ hq)
  case exPredR.exPredL => exact congrArg (Skeleton.cut _) (Tree.shape_existentialPredicateInstance _ _ hq)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
