import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostElimination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.SharedUse
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.IntroductionDescent
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.EvidenceTermination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteBound

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- First compare weighted heights. A smaller producer can face a larger
    consumer after moving through a left rule or an exchange. -/
def SmallerCut (p q x y : Skeleton) : Prop :=
  ProducerDescent.rank x < ProducerDescent.rank p \/ (ProducerDescent.rank x = ProducerDescent.rank p /\ IntroductionDescent.consumerSize y < IntroductionDescent.consumerSize q)


/-- A smaller producer can wait for its consumer to finish. At the same
    producer rank the consumer must already be cut-free, so its size persists. -/
def HandlesCut (p q x y : Skeleton) : Prop :=
  ClosedValueCuts.Value x \/ NeutralCuts.Head x \/
  (x.active = false /\ (ProducerDescent.rank x < ProducerDescent.rank p \/ (y.active = false /\ SmallerCut p q x y)))

/-- Each cut introduced by the sweep can be discharged independently by
    the induction, including cuts nested inside the consumer of another cut. -/
def DescendingInteraction (p q : Skeleton) : Prop :=
  (p.interact q).AllCuts (HandlesCut p q)

/-- The two nested principal tensor cuts have smaller producers, independently
    of the consumer that emerges from the inner cut. -/
theorem DescendingInteraction.tensor {p q r : Skeleton} (fp : p.active = false)
    (fq : q.active = false) (fr : r.active = false) :
    DescendingInteraction (.tensorR p q) (.tensorL r) := by
  simp only [DescendingInteraction, Skeleton.interact, Skeleton.consume.eq_def, Skeleton.produce,
    Skeleton.principal, Skeleton.AllCuts]
  have left : HandlesCut (.tensorR p q) (.tensorL r) p
      (.exchange (.front q.width) (.cut q (.exchange .swap r))) :=
    .inr (.inr (.intro fp (.inl (by simp [ProducerDescent.rank]; omega))))
  have right : HandlesCut (.tensorR p q) (.tensorL r) q (.exchange .swap r) :=
    .inr (.inr (.intro fq (.inl (by simp [ProducerDescent.rank]; omega))))
  exact .intro left (.intro (Skeleton.allCuts_of_inactive fp _)
    (.intro right (.intro (Skeleton.allCuts_of_inactive fq _) (Skeleton.allCuts_of_inactive fr _))))

/-- The unit-producing premise is consumed once and the explicit closed
    evidence producers terminate against arbitrary continuations. -/
theorem DescendingInteraction.factResourceContraction {p q : Skeleton}
    (fp : p.active = false) (fq : q.active = false) :
    DescendingInteraction (.factR p) (.contractFact q) := by
  simp only [DescendingInteraction, Skeleton.interact, Skeleton.consume.eq_def, Skeleton.duplicateFact,
    Skeleton.AllCuts, true_and]
  refine .intro (.inr (.inr (.intro fp (.inl (by simp [ProducerDescent.rank]))))) (.intro (Skeleton.allCuts_of_inactive fp _) ?_)
  exact .intro (.inl .evidence) (.intro (.inl .evidence) (Skeleton.allCuts_of_inactive fq _))

/-- These branches give strictly smaller consumer certificates even when
    direct counting on the contracted reduct would count the producer twice. -/
inductive BranchInteraction {P G} {h : History S N P G} :
    {g d : Context S N P G} -> {a c : Formula S N P G} ->
    Tree .full h g a -> Tree .full h (a :: d) c -> Prop where
  | shared {g d a b c} (v : Tree .full h g a) (l : Tree .full h (a :: d) b)
      (r : Tree .full h (a :: d) c) : BranchInteraction v (.withR l r)
  | splitCopies {g d e a b c} (p : Tree .full h g a)
      (l : Tree .full h (.bang a :: d) b) (r : Tree .full h (.bang a :: e) c) :
      BranchInteraction (.promote p) (.contract (SplitUse.branches l r))
  | sharedCopies {g d a b c} (p : Tree .full h g a)
      (l : Tree .full h (.bang a :: .bang a :: d) b) (r : Tree .full h (.bang a :: .bang a :: d) c) :
      BranchInteraction (.promote p) (.contract (.withR l r))

/-- The only cut-free producer heads which still require a general proof. -/
inductive ResidualHead (demanded : Demand) : Skeleton -> Prop where
  | function (p) : ResidualHead demanded (.lolliR p)
  | promotion (tags) (p) : ResidualHead demanded (.promote tags p)
  | rewrite (n) (p) (pending : RewriteDescent.Blocked demanded p) : ResidualHead demanded (.rewrite n p)

private theorem classify (demanded : Demand) {p : Skeleton} (free : p.active = false)
    (hn : Not (NeutralCuts.Head p)) (he : Not (Exists fun n => p = .facts n))
    (hr : forall n t, p = .rewrite n t -> RewriteDescent.Blocked demanded t)
    (hc : Not (ProducerDescent.Commuting p)) (hi : Not (IntroductionDescent.Covered p)) :
    ResidualHead demanded p := by
  cases p <;> first
    | exact .function _
    | exact .promotion _ _
    | exact .rewrite _ _ (hr _ _ rfl)
    | exact False.elim (hc trivial)
    | exact False.elim (hi trivial)
    | exact False.elim (hn trivial)
    | try contradiction
  case facts n => exact False.elim (he (.intro n rfl))

/-- The unsolved cuts exclude the linear and boxed fragments, descending sweeps,
    and both tensor and additive decompositions of a contracted resource. -/
def ResidualCuts (S : Signature) (N : List (Ty S.arity)) : Prop :=
  forall {P G} {h : History S N P G} {g d a c}
    (p : Tree .full h g a) (q : Tree .full h (a :: d) c),
    p.check = true -> q.check = true -> p.hasCut = false -> q.hasCut = false ->
    ResidualHead (demand a) p.shape -> Not (ClosedValueCuts.Value p.shape) ->
    Not (LinearQuantifiedCuts.Fragment (.cut p.shape q.shape)) ->
    Not (Cost.MELL.Safe (.cut p.shape q.shape)) ->
    Not (DescendingInteraction p.shape q.shape) ->
    Not (BranchInteraction p q) -> Terminates (.cut p q)

private theorem bounded (rest : ResidualCuts S N) (ls rs : Nat) :
    forall {P G} {h : History S N P G} {g d a c}
      (p : Tree .full h g a) (q : Tree .full h (a :: d) c),
      ProducerDescent.rank p.shape = ls -> IntroductionDescent.consumerSize q.shape = rs ->
      p.check = true -> q.check = true -> p.hasCut = false -> q.hasCut = false -> Terminates (.cut p q) := by
  induction ls using Nat.strongRecOn generalizing rs with
  | ind ls left =>
   induction rs using Nat.strongRecOn with
   | ind rs right =>
    intro P G h g d a c p q lp rq ap aq fp fq
    have recur {P' G'} {k : History S N P' G'} {g' d' a' c'}
        (x : Tree .full k g' a') (y : Tree .full k (a' :: d') c')
        (less : SmallerCut p.shape q.shape x.shape y.shape)
        (ax : x.check = true) (ay : y.check = true) (fx : x.hasCut = false) (fy : y.hasCut = false) :
        Terminates (.cut x y) := by
      cases less with
      | inl smaller => exact left _ (by omega) _ x y rfl rfl ax ay fx fy
      | inr pair => exact right _ (by have lt := pair.2; omega) x y (pair.1.trans lp) rfl ax ay fx fy
    have ac := Bool.and_eq_true_iff.mpr (.intro ap aq)
    by_cases head : NeutralCuts.Head p.shape
    . exact NeutralCuts.cutTerminates p head ap q aq (terminatesOfCutFree q fq)
    by_cases value : ClosedValueCuts.Value p.shape
    . exact ClosedValueCuts.cutTerminates p value ap q aq (terminatesOfCutFree q fq)
    by_cases evidence : Exists fun n => p.shape = .facts n
    . let .intro _ shape := evidence
      exact EvidenceCost.cutTerminates p shape ap q aq (terminatesOfCutFree q fq)
    by_cases linear : LinearQuantifiedCuts.Fragment (.cut p.shape q.shape)
    . exact accessibleTerminates _ (LinearQuantifiedCuts.accessible (.cut p q) ac linear)
    by_cases mell : Cost.MELL.Safe (.cut p.shape q.shape)
    . exact accessibleTerminates _ (Cost.MELL.accessible (.cut p q) ac mell)
    have descend (test : Skeleton -> Skeleton -> Prop)
        (cuts : (p.shape.interact q.shape).AllCuts test)
        (smaller : forall x y, test x y -> HandlesCut p.shape q.shape x y) :
        Terminates (.cut p q) := by
      apply (nextTerminates_iff (p := .cut p q) (q := (Tree.cut p q).sweep.val) (.intro rfl rfl)).mp
      apply terminates_of_allCuts (test := test) _ _ ((Tree.cut p q).sweepAccepted ac)
      . rw [(Tree.cut p q).shape_sweep ac, Tree.shape,
          Skeleton.cut_sweep_free (p.shape_active.trans fp) (q.shape_active.trans fq)]
        exact cuts
      . intro _ _ _ _ _ _ _ x y testXY hx hy
        cases smaller _ _ testXY with
        | inl value => exact ClosedValueCuts.cutTerminates x value hx.1 y hy.1 hy.2
        | inr other =>
          cases other with
          | inl head => exact NeutralCuts.cutTerminates x head hx.1 y hy.1 hy.2
          | inr pair =>
            have fx := x.shape_active.symm.trans pair.1
            cases pair.2 with
            | inl small =>
              let .intro fuel done := hy.2
              apply (cutReduceRightTerminates_iff x y fuel hx.2).mp
              exact recur x _ (.inl small) hx.1 (y.reduceAccepted fuel hy.1) fx done
            | inr measured =>
              exact recur x y measured.2 hx.1 hy.1 fx (y.shape_active.symm.trans measured.1)
    by_cases commuting : ProducerDescent.Commuting p.shape
    . exact descend _ (ProducerDescent.interaction p q commuting fp fq)
        (fun _ _ sub => .inr (.inr (.intro sub.1 (.inl sub.2.2))))
    by_cases introHead : IntroductionDescent.Covered p.shape
    . apply descend _ (IntroductionDescent.interaction p q introHead fp aq fq)
      intro x y child
      rcases child with value | smaller | same
      . exact .inl value
      . exact .inr (.inr (.intro smaller.1 (.inl smaller.2)))
      . rw [same.1]
        exact .inr (.inr (.intro (p.shape_active.trans fp)
          (.inr (.intro same.2.1 (.inr (.intro rfl same.2.2))))))
    by_cases descent : DescendingInteraction p.shape q.shape
    . exact descend _ descent (fun _ _ h => h)
    by_cases forks : BranchInteraction p q
    . cases forks with
      | shared v l r =>
        have checks := Bool.and_eq_true_iff.mp aq
        have free := Bool.or_eq_false_iff.mp fq
        apply (SharedUse.cutWith_iff p l r ap checks.1 checks.2).mpr
        exact .intro (recur p l (.inr (.intro rfl (by simp [Tree.shape, IntroductionDescent.consumerSize]; omega))) ap checks.1 fp free.1)
          (recur p r (.inr (.intro rfl (by simp [Tree.shape, IntroductionDescent.consumerSize]; omega))) ap checks.2 fp free.2)
      | splitCopies body l r =>
        have checks := Bool.and_eq_true_iff.mp aq
        have free := Bool.or_eq_false_iff.mp fq
        apply (SplitUse.contractBranches_iff body l r ap checks.1 checks.2).mpr
        exact .intro (recur _ l (.inr (.intro rfl (by simp [SplitUse.branches, Tree.shape, IntroductionDescent.consumerSize]; omega)))
          ap checks.1 fp free.1) (recur _ r (.inr (.intro rfl (by simp [SplitUse.branches, Tree.shape, IntroductionDescent.consumerSize]; omega)))
          ap checks.2 fp free.2)
      | sharedCopies body l r =>
        have checks := Bool.and_eq_true_iff.mp aq
        have free := Bool.or_eq_false_iff.mp fq
        apply (SharedUse.contractWith_iff body l r ap checks.1 checks.2).mpr
        exact .intro (recur _ (.contract l) (.inr (.intro rfl (by simp [Tree.shape, IntroductionDescent.consumerSize]; omega)))
          ap checks.1 fp free.1) (recur _ (.contract r) (.inr (.intro rfl (by simp [Tree.shape, IntroductionDescent.consumerSize]; omega)))
          ap checks.2 fp free.2)
    by_cases exposed : Exists fun n => Exists fun t =>
        p.shape = .rewrite n t /\ Not (RewriteDescent.Blocked (demand a) t)
    . let .intro n (.intro t (.intro shape ready)) := exposed
      apply (nextTerminates_iff (p := .cut p q) (q := (Tree.cut p q).sweep.val) (.intro rfl rfl)).mp
      apply terminates_of_allCuts (test := RewriteDescent.Below p.shape) _ _ ((Tree.cut p q).sweepAccepted ac)
      . rw [(Tree.cut p q).shape_sweep ac, Tree.shape,
          Skeleton.cut_sweep_free (p.shape_active.trans fp) (q.shape_active.trans fq)]
        exact RewriteDescent.belowInteraction p q shape ready fp aq fq
      . intro _ _ _ _ _ _ _ x y below hx hy
        let .intro i fx := hx.2
        let .intro j fy := hy.2
        apply (cutReduceLeftTerminates_iff x y i).mp
        apply (cutReduceRightTerminates_iff _ y j (terminatesOfCutFree _ fx)).mp
        have less := Nat.lt_of_le_of_lt (RewriteDescent.paymentBound x hx.1 below.2 i) below.1
        exact recur _ _ (.inl less) (x.reduceAccepted i hx.1) (y.reduceAccepted j hy.1) fx fy
    have pending : forall n t, p.shape = .rewrite n t -> RewriteDescent.Blocked (demand a) t := by
      intro n t shape
      exact Classical.byContradiction (fun ready => exposed (.intro n (.intro t (.intro shape ready))))
    exact rest p q ap aq fp fq (classify (demand a) (p.shape_active.trans fp) head evidence pending commuting introHead)
      value linear mell descent forks

theorem acceptedAccessible_iff_residualCuts :
    (forall {P G} {h : History S N P G} {g a} (p : Tree .full h g a),
      p.check = true -> Acc Next p) <-> ResidualCuts S N := by
  constructor
  . intro all _ _ _ _ _ _ _ p q ap aq _ _ _ _ _ _ _ _
    exact accessibleTerminates _ (all (.cut p q) (Bool.and_eq_true_iff.mpr (.intro ap aq)))
  . intro rest
    apply acceptedAccessible_iff_remainingCuts.mpr
    intro _ _ _ _ _ _ _ p q ap aq fp fq _ _ _
    exact bounded rest _ _ p q rfl rfl ap aq fp fq

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
