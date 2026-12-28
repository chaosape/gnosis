import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ConsumerShape
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CutEvaluation

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

private def Tree.context {P G} {h : History S N P G} {g : Context S N P G}
    {a : Formula S N P G} (_ : Tree .full h g a) : Context S N P G := g

private theorem produce_zero (d : Demand) (n : Nat) (t : Skeleton) :
    (Skeleton.produce d (.zeroL n) t).active = false := by
  simp [Skeleton.produce, Skeleton.active]

private theorem pure_zero (build : Nat -> Skeleton) (n count i : Nat) :
    (Skeleton.pure (.zeroL n) build count i).active = false := by
  simp [Skeleton.pure, Skeleton.produce, Skeleton.active]

private theorem duplicate_zero (q : Skeleton) (n : Nat) :
    (Skeleton.duplicateFact (.zeroL n) q).active = false := by
  simp [Skeleton.duplicateFact, Skeleton.produce, Skeleton.active]

private theorem generic_zero (block : Nat -> Skeleton -> Skeleton) (q : Skeleton)
    (n count i : Nat) :
    (Skeleton.generic block (.zeroL n) q count i).active = false := by
  simp [Skeleton.generic, Skeleton.produce, Skeleton.active]

/-- Consuming a cut-free tree with an additive-zero producer never leaves an
    active skeleton under any valid focus. This is purely syntactic and does
    not assume that unrestricted cuts terminate. -/
theorem Tree.zeroConsumeInactive {P G} {h : History S N P G} {ds : Context S N P G}
    {c : Formula S N P G} (q : Tree .full h ds c) :
    forall (n : Nat) {a rest}, (f : Focus a ds rest) -> q.hasCut = false ->
      (Skeleton.consume (.zeroL n) q.shape f.index).active = false := by
  induction q with
  | id =>
      intro n a rest f free
      cases f with
      | head =>
          change (Skeleton.consume (.zeroL n) Skeleton.id 0).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp [Skeleton.active]
      | tail i => cases i
  | oneR =>
      intro n a rest f free
      cases f
  | exchange perm q ih =>
      intro n a rest f free
      let pulled := perm.pullback f
      have key := perm.route_pull f
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change (Skeleton.consume (.zeroL n)
        (Skeleton.exchange perm.route q.shape) f.index).active = false
      conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
      rw [key]
      simp only [Skeleton.active]
      exact ih n pulled.selected freeQ
  | oneL q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change (Skeleton.consume (.zeroL n) (Skeleton.oneL q.shape) 0).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          exact produce_zero _ _ _
      | tail f =>
          change (Skeleton.consume (.zeroL n) (Skeleton.oneL q.shape) (f.index + 1)).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [Skeleton.active]
          exact ih n f freeQ
  | tensorR q r ih jh =>
      intro n a rest f free
      have both := Bool.or_eq_false_iff.mp free
      change (Skeleton.consume (.zeroL n)
        (Skeleton.tensorR q.shape r.shape) f.index).active = false
      cases part : f.split q.context r.context with
      | left fq =>
          have key := f.split_index q.context r.context
          rw [part] at key
          simp only [Focus.Split.locate] at key
          have bound : fq.index < q.shape.width := by
            rw [Tree.shape_width]
            exact fq.index_lt
          rw [show f.index = fq.index from key.symm]
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [bound, ite_true, Skeleton.active, Bool.or_eq_false_iff]
          exact .intro (ih n fq both.1) ((Tree.shape_active r).trans both.2)
      | right fr =>
          have key := f.split_index q.context r.context
          rw [part] at key
          simp only [Focus.Split.locate] at key
          rw [show f.index = q.context.length + fr.index from key.symm]
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          have notBound : Not (q.context.length + fr.index < q.context.length) :=
            Nat.not_lt_of_ge (Nat.le_add_right _ _)
          rw [Tree.shape_width]
          change (if q.context.length + fr.index < q.context.length then
              ((Skeleton.zeroL n).consume q.shape (q.context.length + fr.index)).tensorR r.shape
            else
              Skeleton.exchange (Route.swapBlocks q.context.length (Skeleton.zeroL n).width)
                (q.shape.tensorR ((Skeleton.zeroL n).consume r.shape
                  (q.context.length + fr.index - q.context.length)))).active = false
          rw [ite_eq_right notBound]
          simp only [Skeleton.active, Tree.shape_active, both.1, Bool.false_or, Nat.add_sub_cancel_left]
          exact jh n fr both.2
  | tensorL q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change (Skeleton.consume (.zeroL n) (Skeleton.tensorL q.shape) 0).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          exact produce_zero _ _ _
      | tail f =>
          change (Skeleton.consume (.zeroL n) (Skeleton.tensorL q.shape) f.index.succ).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [Skeleton.active]
          exact ih n (Focus.tail (Focus.tail f)) freeQ
  | lolliR q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change (Skeleton.consume (.zeroL n) (Skeleton.lolliR q.shape) f.index).active = false
      conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
      simp only [Skeleton.active]
      exact ih n (Focus.tail f) freeQ
  | lolliL q r ih jh =>
      intro n a rest f free
      have both := Bool.or_eq_false_iff.mp free
      cases f with
      | head =>
          change (Skeleton.consume (.zeroL n) (Skeleton.lolliL q.shape r.shape) 0).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          exact produce_zero _ _ _
      | tail f =>
          cases part : f.split q.context r.context.tail with
          | left fq =>
              have key := f.split_index q.context r.context.tail
              rw [part] at key
              simp only [Focus.Split.locate] at key
              have bound : fq.index < q.shape.width := by
                rw [Tree.shape_width]
                exact fq.index_lt
              change (Skeleton.consume (.zeroL n)
                (Skeleton.lolliL q.shape r.shape) (f.index + 1)).active = false
              rw [show f.index = fq.index from key.symm]
              conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
              simp only [bound, ite_true, Skeleton.active, Bool.or_eq_false_iff]
              exact .intro (ih n fq both.1) ((Tree.shape_active r).trans both.2)
          | right fr =>
              have key := f.split_index q.context r.context.tail
              rw [part] at key
              simp only [Focus.Split.locate] at key
              change (Skeleton.consume (.zeroL n)
                (Skeleton.lolliL q.shape r.shape) (f.index + 1)).active = false
              rw [show f.index = q.context.length + fr.index from key.symm]
              conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
              have notBound : Not (q.context.length + fr.index < q.context.length) :=
                Nat.not_lt_of_ge (Nat.le_add_right _ _)
              rw [Tree.shape_width]
              change (if q.context.length + fr.index < q.context.length then
                  Skeleton.exchange (Route.front (Skeleton.zeroL n).width).reverse
                    (((Skeleton.zeroL n).consume q.shape
                      (q.context.length + fr.index)).lolliL r.shape)
                else
                  Skeleton.exchange (Route.swapBlocks (q.context.length + 1)
                    (Skeleton.zeroL n).width)
                    (q.shape.lolliL (Skeleton.exchange
                      (Route.front (Skeleton.zeroL n).width)
                      ((Skeleton.zeroL n).consume r.shape
                        (q.context.length + fr.index - q.context.length + 1))))).active = false
              rw [ite_eq_right notBound]
              simp only [Skeleton.active, Tree.shape_active, both.1, Bool.false_or, Nat.add_sub_cancel_left]
              exact jh n (Focus.tail fr) both.2
  | withR q r ih jh =>
      intro n a rest f free
      have both := Bool.or_eq_false_iff.mp free
      change (Skeleton.consume (.zeroL n) (Skeleton.withR q.shape r.shape) f.index).active = false
      conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
      simp only [Skeleton.active, Bool.or_eq_false_iff]
      exact .intro (ih n f both.1) (jh n f both.2)
  | withL1 q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change (Skeleton.consume (.zeroL n) (Skeleton.withL1 q.shape) 0).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          exact produce_zero _ _ _
      | tail f =>
          change (Skeleton.consume (.zeroL n) (Skeleton.withL1 q.shape) f.index.succ).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [Skeleton.active]
          exact ih n (Focus.tail f) freeQ
  | withL2 q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change (Skeleton.consume (.zeroL n) (Skeleton.withL2 q.shape) 0).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          exact produce_zero _ _ _
      | tail f =>
          change (Skeleton.consume (.zeroL n) (Skeleton.withL2 q.shape) f.index.succ).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [Skeleton.active]
          exact ih n (Focus.tail f) freeQ
  | plusR1 q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change (Skeleton.consume (.zeroL n) (Skeleton.plusR1 q.shape) f.index).active = false
      conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
      simp only [Skeleton.active]
      exact ih n f freeQ
  | plusR2 q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change (Skeleton.consume (.zeroL n) (Skeleton.plusR2 q.shape) f.index).active = false
      conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
      simp only [Skeleton.active]
      exact ih n f freeQ
  | plusL q r ih jh =>
      intro n a rest f free
      have both := Bool.or_eq_false_iff.mp free
      cases f with
      | head =>
          change (Skeleton.consume (.zeroL n)
            (Skeleton.plusL q.shape r.shape) 0).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          exact produce_zero _ _ _
      | tail f =>
          change (Skeleton.consume (.zeroL n)
            (Skeleton.plusL q.shape r.shape) f.index.succ).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [Skeleton.active, Bool.or_eq_false_iff]
          exact .intro (ih n (Focus.tail f) both.1) (jh n (Focus.tail f) both.2)
  | topR =>
      intro n a rest f free
      dsimp only [Tree.shape]
      conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
      simp [Skeleton.active]
  | zeroL =>
      intro n a rest f free
      dsimp only [Tree.shape]
      cases f with
      | head =>
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          exact produce_zero _ _ _
      | tail f =>
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          rfl
  | promote q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change (Skeleton.consume (.zeroL n)
        (Skeleton.promote (flags ds) q.shape) f.index).active = false
      conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
      exact produce_zero _ _ _
  | derelict q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change (Skeleton.consume (.zeroL n) (Skeleton.derelict q.shape) 0).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          exact produce_zero _ _ _
      | tail f =>
          change (Skeleton.consume (.zeroL n) (Skeleton.derelict q.shape) f.index.succ).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [Skeleton.active]
          exact ih n (Focus.tail f) freeQ
  | weaken q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change (Skeleton.consume (.zeroL n) (Skeleton.weaken q.shape) 0).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          exact produce_zero _ _ _
      | tail f =>
          change (Skeleton.consume (.zeroL n) (Skeleton.weaken q.shape) f.index.succ).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [Skeleton.active]
          exact ih n f freeQ
  | contract q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change (Skeleton.consume (.zeroL n) (Skeleton.contract q.shape) 0).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          exact produce_zero _ _ _
      | tail f =>
          change (Skeleton.consume (.zeroL n) (Skeleton.contract q.shape) f.index.succ).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [Skeleton.active]
          exact ih n (Focus.tail (Focus.tail f)) freeQ
  | allR q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change (Skeleton.consume (.zeroL n) (Skeleton.allR q.shape) f.index).active = false
      conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
      simp only [Skeleton.active]
      erw [<- Focus.index_map f (Formula.substitute
        (Logic.HigherOrder.Quantified.weakeningSubstitution _))]
      exact ih n (f.map (Formula.substitute
        (Logic.HigherOrder.Quantified.weakeningSubstitution _))) freeQ
  | allL value q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change (Skeleton.consume (.zeroL n) (Skeleton.allL q.shape) 0).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          exact produce_zero _ _ _
      | tail f =>
          change (Skeleton.consume (.zeroL n) (Skeleton.allL q.shape)
            f.index.succ).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [Skeleton.active]
          exact ih n (Focus.tail f) freeQ
  | exR value q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change (Skeleton.consume (.zeroL n) (Skeleton.exR q.shape) f.index).active = false
      conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
      simp only [Skeleton.active]
      exact ih n f freeQ
  | exL q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change (Skeleton.consume (.zeroL n) (Skeleton.exL q.shape) 0).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          exact produce_zero _ _ _
      | tail f =>
          change (Skeleton.consume (.zeroL n) (Skeleton.exL q.shape)
            f.index.succ).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [Skeleton.active]
          erw [<- Focus.index_map f (Formula.substitute
            (Logic.HigherOrder.Quantified.weakeningSubstitution _))]
          exact ih n (Focus.tail (f.map (Formula.substitute
            (Logic.HigherOrder.Quantified.weakeningSubstitution _)))) freeQ
  | allPredR q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change (Skeleton.consume (.zeroL n) (Skeleton.allPredR q.shape) f.index).active = false
      conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
      simp only [Skeleton.active]
      erw [<- Focus.index_map f (Formula.rename (fun i => .there i))]
      exact ih n (f.map (Formula.rename (fun i => .there i))) freeQ
  | allPredL value q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change (Skeleton.consume (.zeroL n) (Skeleton.allPredL q.shape) 0).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          exact produce_zero _ _ _
      | tail f =>
          change (Skeleton.consume (.zeroL n) (Skeleton.allPredL q.shape)
            f.index.succ).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [Skeleton.active]
          exact ih n (Focus.tail f) freeQ
  | exPredR value q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change (Skeleton.consume (.zeroL n) (Skeleton.exPredR q.shape) f.index).active = false
      conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
      simp only [Skeleton.active]
      exact ih n f freeQ
  | exPredL q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change (Skeleton.consume (.zeroL n) (Skeleton.exPredL q.shape) 0).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          exact produce_zero _ _ _
      | tail f =>
          change (Skeleton.consume (.zeroL n) (Skeleton.exPredL q.shape)
            f.index.succ).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [Skeleton.active]
          erw [<- Focus.index_map f (Formula.rename (fun i => .there i))]
          exact ih n (Focus.tail (f.map (Formula.rename (fun i => .there i)))) freeQ
  | blockR q ih =>
      rename_i s allowed h0 bodies sideContext b
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change (Skeleton.consume (.zeroL n)
        (Skeleton.blockR bodies.length q.shape) f.index).active = false
      cases part : f.split (bodies.map (Formula.nabla s allowed)) sideContext with
      | left body =>
          have key := f.split_index (bodies.map (Formula.nabla s allowed)) sideContext
          rw [part] at key
          simp only [Focus.Split.locate] at key
          have bound : body.index < bodies.length := by
            simpa only [List.length_map] using body.index_lt
          rw [show f.index = body.index from key.symm]
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [bound, ite_true]
          exact generic_zero _ _ _ _ _
      | right right =>
          have key := f.split_index (bodies.map (Formula.nabla s allowed)) sideContext
          rw [part] at key
          simp only [Focus.Split.locate, List.length_map] at key
          have notBound : Not (bodies.length + right.index < bodies.length) :=
            Nat.not_lt_of_ge (Nat.le_add_right _ _)
          rw [show f.index = bodies.length + right.index from key.symm]
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [notBound, ite_false, Skeleton.active, Nat.add_sub_cancel_left]
          have member := ih n ((right.map (Formula.substitute
            (Logic.HigherOrder.Quantified.weakeningSubstitution s))).appendLeft bodies) freeQ
          erw [Focus.index_left] at member
          erw [Focus.index_map] at member
          exact member
  | blockL q ih =>
      rename_i s allowed h0 bodies sideContext b
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change (Skeleton.consume (.zeroL n)
        (Skeleton.blockL bodies.length q.shape) f.index).active = false
      cases part : f.split (bodies.map (Formula.nabla s allowed)) sideContext with
      | left body =>
          have key := f.split_index (bodies.map (Formula.nabla s allowed)) sideContext
          rw [part] at key
          simp only [Focus.Split.locate] at key
          have bound : body.index < bodies.length := by
            simpa only [List.length_map] using body.index_lt
          rw [show f.index = body.index from key.symm]
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [bound, ite_true]
          exact generic_zero _ _ _ _ _
      | right right =>
          have key := f.split_index (bodies.map (Formula.nabla s allowed)) sideContext
          rw [part] at key
          simp only [Focus.Split.locate, List.length_map] at key
          have notBound : Not (bodies.length + right.index < bodies.length) :=
            Nat.not_lt_of_ge (Nat.le_add_right _ _)
          rw [show f.index = bodies.length + right.index from key.symm]
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [notBound, ite_false, Skeleton.active, Nat.add_sub_cancel_left]
          have member := ih n ((right.map (Formula.substitute
            (Logic.HigherOrder.Quantified.weakeningSubstitution s))).appendLeft bodies) freeQ
          erw [Focus.index_left] at member
          erw [Focus.index_map] at member
          exact member
  | cut q r iq ir =>
      intro n a rest f free
      cases free
  | factR evidence q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change (Skeleton.consume (.zeroL n) (Skeleton.factR q.shape) f.index).active = false
      conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
      simp only [Skeleton.active]
      exact ih n f freeQ
  | factL value q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change (Skeleton.consume (.zeroL n) (Skeleton.factL q.shape) 0).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          exact pure_zero (fun j => Skeleton.weakenList (List.replicate j false) q.shape) 1 0 0
      | tail f =>
          change (Skeleton.consume (.zeroL n) (Skeleton.factL q.shape)
            f.index.succ).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [Skeleton.active]
          exact ih n f freeQ
  | contractFact value q ih =>
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      cases f with
      | head =>
          change (Skeleton.consume (.zeroL n) (Skeleton.contractFact q.shape) 0).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          exact duplicate_zero q.shape n
      | tail f =>
          change (Skeleton.consume (.zeroL n) (Skeleton.contractFact q.shape)
            f.index.succ).active = false
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [Skeleton.active]
          exact ih n (Focus.tail (Focus.tail f)) freeQ
  | facts evidence =>
      intro n a rest f free
      change (Skeleton.consume (.zeroL n) (Skeleton.facts _) f.index).active = false
      conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
      exact pure_zero _ _ _ _
  | absurdFacts evidence =>
      rename_i fs side conclusion
      intro n a rest f free
      change (Skeleton.consume (.zeroL n)
        (Skeleton.absurdFacts fs.length side.length) f.index).active = false
      conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
      by_cases bound : f.index < fs.length
      case pos =>
        simp only [bound, ite_true]
        exact pure_zero _ _ _ _
      case neg =>
        simp only [bound, ite_false, Skeleton.active]
  | rewrite evidence q ih =>
      rename_i fs sideContext source target
      intro n a rest f free
      have freeQ : q.hasCut = false := by simpa [Tree.hasCut] using free
      change (Skeleton.consume (.zeroL n) (Skeleton.rewrite fs.length q.shape) f.index).active = false
      cases part : f.split (fs.map Formula.fact) sideContext with
      | left pure =>
          have key := f.split_index (fs.map Formula.fact) sideContext
          rw [part] at key
          simp only [Focus.Split.locate] at key
          have bound : pure.index < fs.length := by
            simpa only [List.length_map] using pure.index_lt
          rw [show f.index = pure.index from key.symm]
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [bound, ite_true]
          exact pure_zero _ _ _ _
      | right right =>
          have key := f.split_index (fs.map Formula.fact) sideContext
          rw [part] at key
          simp only [Focus.Split.locate, List.length_map] at key
          have notBound : Not (fs.length + right.index < fs.length) :=
            Nat.not_lt_of_ge (Nat.le_add_right _ _)
          rw [show f.index = fs.length + right.index from key.symm]
          conv => lhs; rw [Skeleton.consume.eq_def]; dsimp only
          simp only [notBound, ite_false, Skeleton.active, Nat.add_sub_cancel_left]
          exact ih n right freeQ

/-- A cut with a zero-left producer and a terminating consumer also terminates.
    The real strategy first evaluates the consumer. Once the consumer is
    cut-free, consuming it with `zeroL` leaves an inactive skeleton, so one
    final sweep removes the cut. -/
theorem Tree.zeroL_cutTerminates {P G} {h : History S N P G}
    {g d : Context S N P G} {a c : Formula S N P G}
    (q : Tree .full h (a :: d) c) (ok : q.check = true) (finite : Terminates q) :
    Terminates (.cut (Tree.zeroL (m := .full) (g := h) (Gamma := g) (C := a)) q) := by
  let p : Tree .full h (.fixed .zero :: g) a := Tree.zeroL
  have acc := terminatesAccessible q finite
  clear finite
  revert ok
  induction acc with
  | intro q _ ih =>
      intro ok
      cases free : q.hasCut with
      | true =>
          have step : Next (.cut p q.sweep.val) (.cut p q) :=
            p.cutRightStep q rfl free
          have swept : Next q.sweep.val q := .intro free rfl
          exact (nextTerminates_iff step).mp
            (ih q.sweep.val swept (swept.accepted ok))
      | false =>
          let reduced := p.consumerCut q .head
          have shape : reduced.tree.shape =
              Skeleton.consume p.shape q.shape 0 :=
            Tree.shape_consumerCut p q .head rfl ok rfl free
          have inactive :
              (Skeleton.consume (.zeroL g.length) q.shape 0).active = false :=
            q.zeroConsumeInactive g.length .head free
          have noCut : reduced.tree.hasCut = false := by
            rw [<- Tree.shape_active]
            rw [shape]
            rw [show p.shape = .zeroL g.length from rfl]
            exact inactive
          have step : Next reduced.tree (.cut p q) := by
            refine .intro rfl ?_
            change reduced.tree = (Tree.cut p q).sweep.val
            simp only [Tree.sweep, p, Tree.hasCut, free, Bool.false_eq_true, dite_false]
            rfl
          exact (nextTerminates_iff step).mp (terminatesOfCutFree reduced.tree noCut)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
