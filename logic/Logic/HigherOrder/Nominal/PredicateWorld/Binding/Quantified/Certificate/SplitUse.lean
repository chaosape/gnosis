import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ShapeEvaluation
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ExponentialCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.BinaryTermination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ExchangeMembership

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

namespace SplitUse

/-- Put the two distinguished occurrences at the front. Their side contexts
    stay in their original order and can contain the same formula. -/
def branches {d e : Context S N P G} {a b c f}
    (l : Tree .full h (a :: d) b) (r : Tree .full h (c :: e) f) :
    Tree .full h (a :: c :: (d ++ e)) (.tensor b f) :=
  .exchange (.cons a (Permutation.pullFront c d e)) (.tensorR l r)

private def pair (n : Nat) (l r : Skeleton) :=
  Skeleton.exchange (.keep (.front n)) (.tensorR l r)

private theorem branches_shape {d e : Context S N P G} {a b c f}
    (l : Tree .full h (a :: d) b) (r : Tree .full h (c :: e) f) :
    (branches l r).shape = pair d.length l.shape r.shape := by
  simp only [branches, pair, Tree.shape, Permutation.route, Permutation.route_pullFront]

private theorem under_at (n : Nat) (r : Route) :
    ((Route.under n r).pull n).1 = n + (r.pull 0).1 := by
  induction n with
  | zero => simp [Route.under]
  | succ n ih => rw [Route.under, Route.pull_keep_succ]; simp only [ih, Nat.succ_add]

private theorem interact_ne {p : Skeleton} (h : Not (p = .id)) (q : Skeleton) :
    p.interact q = p.consume q 0 := by unfold Skeleton.interact; split <;> simp_all

/-- One root interaction sends the inner producer to the left branch. -/
private theorem firstUse (v l r : Skeleton) (m : Nat) (pos : 0 < l.width) :
    v.interact (pair m l r) =
      .exchange (.under v.width (.front m)) (.tensorR (v.interact l) r) := by
  by_cases id : v = .id
  . subst v
    rfl
  rw [interact_ne id, interact_ne id, pair, Skeleton.consume.eq_def]
  simp only [Route.pull_keep_zero]
  conv => lhs; rw [Skeleton.consume.eq_def]
  simp only [pos, ite_true]

private def wraps : List Route -> Skeleton -> Skeleton
  | [], p => p
  | r :: rs, p => .exchange r (wraps rs p)

private theorem wraps_eval {p x : Skeleton} (e : p.Evaluates x) (rs : List Route) :
    (wraps rs p).Evaluates (wraps rs x) := by
  induction rs with
  | nil => exact e
  | cons r rs ih => exact ih.exchange r

private theorem secondUse (u x r : Skeleton) (n m : Nat) (width : x.width = n + m) :
    Exists fun rs => u.interact (.exchange (.front n)
      (.exchange (.under n (.front m)) (.tensorR x r))) =
      wraps rs (.tensorR x (u.interact r)) := by
  by_cases id : u = .id
  . subst u
    exact .intro [.front n, .under n (.front m)] rfl
  refine .intro [.under u.width ((Route.front n).pull 0).2,
    .under u.width ((Route.under n (.front m)).pull n).2, .swapBlocks x.width u.width] ?_
  rw [interact_ne id, interact_ne id, Skeleton.consume.eq_def]
  simp only
  conv => lhs; arg 2; rw [Skeleton.consume.eq_def]
  simp only [Route.front_at_zero, under_at]
  conv => lhs; arg 2; arg 2; rw [Skeleton.consume.eq_def]
  simp only [width, Nat.lt_irrefl, ite_false, Nat.sub_self]
  rfl

/-- Each branch can be evaluated independently. Only exchange nodes and the
    tensor constructor remain around the two cut-free results. -/
private theorem together {u v l r u0 v0 l0 r0 x y : Skeleton}
    (eu : u.Evaluates u0) (ev : v.Evaluates v0) (el : l.Evaluates l0) (er : r.Evaluates r0)
    (ex : (Skeleton.cut v l).Evaluates x) (ey : (Skeleton.cut u r).Evaluates y)
    (n m : Nat) (wv : v0.width = n) (wl : 0 < l0.width) (wx : x.width = n + m) :
    Exists fun rs => (Skeleton.cut u (.exchange (.front n) (.cut v (pair m l r)))).Evaluates
      (wraps rs (.tensorR x y)) := by
  have left := (Skeleton.evaluates_cut_iff ev el x).mp ex
  have right := (Skeleton.evaluates_cut_iff eu er y).mp ey
  have nj : (pair m l r).Evaluates (pair m l0 r0) := (el.tensor er).exchange (.keep (.front m))
  have inner := (Skeleton.evaluates_cut_iff ev nj _).mpr (by
    rw [firstUse v0 l0 r0 m wl, wv]
    exact (left.tensor (Skeleton.Evaluates.done er.free)).exchange _)
  let .intro rs route := secondUse u0 x r0 n m wx
  refine .intro rs ((Skeleton.evaluates_cut_iff eu (inner.exchange (.front n)) _).mpr ?_)
  rw [route]
  exact wraps_eval ((Skeleton.Evaluates.done ex.free).tensor right) rs

theorem twoUseTerminates {g k d e : Context S N P G} {a b c}
    (u : Tree .full h g a) (v : Tree .full h k a)
    (l : Tree .full h (a :: d) b) (r : Tree .full h (a :: e) c)
    (au : u.check = true) (av : v.check = true) (al : l.check = true) (ar : r.check = true)
    (left : Terminates (.cut v l)) (right : Terminates (.cut u r)) :
    Terminates (twoUseInteraction u v (branches l r)) := by
  let .intro u0 hu := u.evaluates_of_terminates au (cutProducerTerminates u r right)
  let .intro v0 hv := v.evaluates_of_terminates av (cutProducerTerminates v l left)
  let .intro l0 hl := l.evaluates_of_terminates al (cutConsumerTerminates v l left)
  let .intro r0 hr := r.evaluates_of_terminates ar (cutConsumerTerminates u r right)
  let .intro x hx := (Tree.cut v l).evaluates_of_terminates
    (Bool.and_eq_true_iff.mpr (.intro av al)) left
  let .intro y hy := (Tree.cut u r).evaluates_of_terminates
    (Bool.and_eq_true_iff.mpr (.intro au ar)) right
  let .intro rs eval := together hu.1 hv.1 hl.1 hr.1 hx.1 hy.1 k.length d.length hv.2
    (by rw [hl.2]; exact Nat.zero_lt_succ _) (hx.2.trans List.length_append)
  apply Tree.terminates_of_evaluates _ (by
    simp [twoUseInteraction, branches, Tree.check, fullMode, au, av, al, ar])
  simpa only [twoUseInteraction, Tree.shape, Permutation.route_pullFront, branches_shape] using eval

private theorem peel {p z : Skeleton} (rs : List Route) (e : (wraps rs p).Evaluates z) :
    Exists fun w => p.Evaluates w := by
  induction rs generalizing z with
  | nil => exact .intro z e
  | cons r rs ih =>
    let .intro x hx := Skeleton.Evaluates.exchange_inv e
    exact ih hx.1

private theorem apart {u v l r out : Skeleton} {n m : Nat}
    (e : (Skeleton.cut u (.exchange (.front n) (.cut v (pair m l r)))).Evaluates out)
    (wv : forall v0, v.Evaluates v0 -> v0.width = n)
    (wl : forall l0, l.Evaluates l0 -> 0 < l0.width)
    (wx : forall x, (Skeleton.cut v l).Evaluates x -> x.width = n + m) :
    (Exists fun x => (Skeleton.cut v l).Evaluates x) /\
    (Exists fun y => (Skeleton.cut u r).Evaluates y) := by
  let .intro u0 (.intro _ operands) := e.cut_inputs
  let .intro inner hi := operands.2.exchange_inv
  let .intro v0 (.intro _ inn) := hi.1.cut_inputs
  let .intro _ hp := Skeleton.Evaluates.exchange_inv inn.2
  let .intro l0 (.intro r0 hf) := Skeleton.Evaluates.tensor_inv hp.1
  have el := hf.1
  have er := hf.2.1
  have epair : (pair m l r).Evaluates (pair m l0 r0) := (el.tensor er).exchange _
  have ei := (Skeleton.evaluates_cut_iff inn.1 epair inner).mp hi.1
  rw [firstUse _ _ _ _ (wl _ el), wv _ inn.1] at ei
  let .intro _ hex := ei.exchange_inv
  let .intro x (.intro _ split) := hex.1.tensor_inv
  have ex := (Skeleton.evaluates_cut_iff inn.1 el x).mpr split.1
  have innerRun := (Skeleton.evaluates_cut_iff inn.1 epair _).mpr (by
    rw [firstUse _ _ _ _ (wl _ el), wv _ inn.1]
    exact (split.1.tensor (Skeleton.Evaluates.done er.free)).exchange _)
  have last := (Skeleton.evaluates_cut_iff operands.1 (innerRun.exchange (.front n)) out).mp e
  let .intro rs route := secondUse u0 x r0 n m (wx _ ex)
  rw [route] at last
  let .intro z finished := peel rs last
  let .intro _ (.intro y results) := Skeleton.Evaluates.tensor_inv finished
  exact .intro (.intro x ex) (.intro y ((Skeleton.evaluates_cut_iff operands.1 er y).mpr results.2.1))

/-- For a split tensor the two-argument interaction finishes exactly when
    each branch finishes with its own producer. This also covers active inputs. -/
theorem twoUseTerminates_iff {g k d e : Context S N P G} {a b c}
    (u : Tree .full h g a) (v : Tree .full h k a)
    (l : Tree .full h (a :: d) b) (r : Tree .full h (a :: e) c)
    (au : u.check = true) (av : v.check = true) (al : l.check = true) (ar : r.check = true) :
    Terminates (twoUseInteraction u v (branches l r)) <->
      Terminates (.cut v l) /\ Terminates (.cut u r) := by
  refine .intro ?_ (fun parts => twoUseTerminates u v l r au av al ar parts.1 parts.2)
  intro finite
  let .intro z hz := Tree.evaluates_of_terminates _ (by
    simp [twoUseInteraction, branches, Tree.check, fullMode, au, av, al, ar]) finite
  have routed := hz.1
  simp only [twoUseInteraction, Tree.shape, Permutation.route_pullFront, branches_shape] at routed
  have parts := apart routed (fun _ ev => v.evaluated_width av ev)
    (fun _ el => by rw [l.evaluated_width al el]; exact Nat.zero_lt_succ _)
    (fun _ ex => ((Tree.cut v l).evaluated_width (Bool.and_eq_true_iff.mpr (.intro av al)) ex).trans
      List.length_append)
  let .intro _ left := parts.1
  let .intro _ right := parts.2
  exact .intro (Tree.terminates_of_evaluates _ (Bool.and_eq_true_iff.mpr (.intro av al)) left)
    (Tree.terminates_of_evaluates _ (Bool.and_eq_true_iff.mpr (.intro au ar)) right)

theorem branchesTest {d e : Context S N P G} {a b c} (x : Candidates.Saturated h a)
    (l : Tree .full h (a :: d) b) (r : Tree .full h (a :: e) c)
    (left : Candidates.Tests x.predicate l) (right : Candidates.Tests x.predicate r) :
    Candidates.TwoUseTest x (branches l r) := by
  refine .intro (.intro (by simp [branches, Tree.check, left.1.1, right.1.1]) ?_) ?_
  . exact (UnarySweep.exchange _).terminates _ (BinarySweep.tensorR.terminates _ _ left.1.2 right.1.2)
  . intro g k u v hu hv
    exact twoUseTerminates u v l r (x.membersTerminate u hu).1 (x.membersTerminate v hv).1
      left.1.1 right.1.1 (left.2 v hv) (right.2 u hu)

/-- Contracts an exponential into two separately certified tests. Repeated
    application builds finite trees of uses with arbitrary leaf continuations. -/
theorem contractTest {d e : Context S N P G} {a b c} (x : Candidates.Saturated h a)
    (l : Tree .full h (.bang a :: d) b) (r : Tree .full h (.bang a :: e) c)
    (left : Candidates.Tests (Candidates.exponential x).predicate l)
    (right : Candidates.Tests (Candidates.exponential x).predicate r) :
    Candidates.Tests (Candidates.exponential x).predicate (.contract (branches l r)) :=
  Candidates.exponentialContractTest x _ (branchesTest _ l r left right)

theorem contractionWrapper (fs : List Bool) : Skeleton.SweepWrapper (Skeleton.contractList fs) := by
  induction fs with
  | nil => exact .mk (fun _ => rfl) (fun _ => rfl)
  | cons b fs ih =>
    cases b <;> constructor <;> intro p <;>
      simp only [Skeleton.contractList, Skeleton.active, Skeleton.sweep, ih.active, ih.sweep,
        Bool.false_eq_true, ite_false, ite_true]

private theorem exchangeWrapper (r : Route) : Skeleton.SweepWrapper (Skeleton.exchange r) :=
  .mk (fun _ => rfl) (fun _ => rfl)

private theorem promotionWrapper (bs : List Bool) : Skeleton.SweepWrapper (Skeleton.promote bs) :=
  .mk (fun _ => rfl) (fun _ => rfl)

private theorem contractWrapper : Skeleton.SweepWrapper Skeleton.contract :=
  .mk (fun _ => rfl) (fun _ => rfl)

private def doubleCut (n : Nat) (p q : Skeleton) :=
  Skeleton.cut p (.exchange (.front n) (.cut p q))

private theorem doubleCongr {p p' q q' : Skeleton} (n : Nat)
    (hp : Skeleton.SameResults p p') (hq : Skeleton.SameResults q q') :
    Skeleton.SameResults (doubleCut n p q) (doubleCut n p' q') :=
  hp.cut ((exchangeWrapper _).congr (hp.cut hq))

private theorem promotedRoot (bs : List Bool) (b q : Skeleton) :
    (Skeleton.promote bs b).interact (.contract q) =
      Skeleton.contractList bs (doubleCut bs.length (.promote bs b) q) := by
  rw [show (Skeleton.promote bs b).interact (.contract q) =
    Skeleton.consume (.promote bs b) (.contract q) 0 from rfl, Skeleton.consume.eq_def]
  rfl

private theorem promotedContract_results (bs : List Bool) (b q : Skeleton) :
    Skeleton.SameResults (Skeleton.cut (.promote bs b) (.contract q))
      (Skeleton.contractList bs (doubleCut bs.length (.promote bs b) q)) := by
  intro z
  constructor
  . intro ez
    let .intro _ (.intro _ operands) := ez.cut_inputs
    let .intro b0 eb := (promotionWrapper bs).invert operands.1
    let .intro q0 eq := contractWrapper.invert operands.2
    have promo := (promotionWrapper bs).eval eb.1
    have inner := (Skeleton.evaluates_cut_iff promo (contractWrapper.eval eq.1) z).mp ez
    rw [promotedRoot] at inner
    exact ((contractionWrapper bs).congr (doubleCongr bs.length promo.sameResults eq.1.sameResults) z).mpr inner
  . intro ez
    let .intro x ex := (contractionWrapper bs).invert ez
    let .intro _ (.intro _ operands) := Skeleton.Evaluates.cut_inputs ex.1
    let .intro b0 eb := (promotionWrapper bs).invert operands.1
    let .intro _ inner := operands.2.exchange_inv
    let .intro _ (.intro q0 eq) := inner.1.cut_inputs
    have promo := (promotionWrapper bs).eval eb.1
    apply (Skeleton.evaluates_cut_iff promo (contractWrapper.eval eq.2) z).mpr
    rw [promotedRoot]
    exact ((contractionWrapper bs).congr (doubleCongr bs.length promo.sameResults eq.2.sameResults) z).mp ez

private theorem promotedContract_iff (bs : List Bool) (b q : Skeleton) :
    (Exists fun z => (Skeleton.cut (.promote bs b) (.contract q)).Evaluates z) <->
    (Exists fun x => (doubleCut bs.length (.promote bs b) q).Evaluates x) := by
  rw [exists_congr (promotedContract_results bs b q)]
  constructor
  . intro done
    let .intro z ez := done
    let .intro x ex := (contractionWrapper bs).invert ez
    exact .intro x ex.1
  . intro done
    let .intro x ex := done
    exact .intro _ ((contractionWrapper bs).eval ex)

/-- The back end contracts the producer's reusable context around exactly
    two copies. These extra structural steps preserve and reflect termination. -/
theorem contractInteraction_iff {g d : Context S N P G} {a c}
    (p : Tree .full h g a) (q : Tree .full h (.bang a :: .bang a :: d) c)
    (ap : (Tree.promote p).check = true) (aq : q.check = true) :
    Terminates (.cut (.promote p) (.contract q)) <->
      Terminates (twoUseInteraction (.promote p) (.promote p) q) := by
  have ac : (Tree.cut (.promote p) (.contract q)).check = true :=
    Bool.and_eq_true_iff.mpr (.intro ap aq)
  have ad : (twoUseInteraction (.promote p) (.promote p) q).check = true := by
    change ((Tree.promote p).check && ((Tree.promote p).check && q.check)) = true
    rw [ap, aq]
    rfl
  have width : (flags g).length = g.length := by simp [flags]
  constructor
  . intro finished
    let .intro z hz := Tree.evaluates_of_terminates _ ac finished
    let .intro x ex := (promotedContract_iff (flags g) p.shape q.shape).mp (.intro z hz.1)
    apply Tree.terminates_of_evaluates _ ad
    simpa only [twoUseInteraction, Tree.shape, Permutation.route_pullFront, doubleCut, width] using ex
  . intro finished
    let .intro x hx := Tree.evaluates_of_terminates _ ad finished
    have both : (doubleCut (flags g).length (.promote (flags g) p.shape) q.shape).Evaluates x := by
      simpa only [twoUseInteraction, Tree.shape, Permutation.route_pullFront, doubleCut, width] using hx.1
    let .intro z ez := (promotedContract_iff (flags g) p.shape q.shape).mpr (.intro x both)
    exact Tree.terminates_of_evaluates _ ac ez

theorem contractBranches_iff {g d e : Context S N P G} {a b c}
    (p : Tree .full h g a)
    (l : Tree .full h (.bang a :: d) b) (r : Tree .full h (.bang a :: e) c)
    (ap : (Tree.promote p).check = true) (al : l.check = true) (ar : r.check = true) :
    Terminates (.cut (.promote p) (.contract (branches l r))) <->
    Terminates (.cut (.promote p) l) /\ Terminates (.cut (.promote p) r) :=
  (contractInteraction_iff p (branches l r) ap (Bool.and_eq_true_iff.mpr (.intro al ar))).trans
    (twoUseTerminates_iff _ _ l r ap ap al ar)

/-- The principal contraction and its explicit expansion have the same
    final shapes. Keep the contraction of captures on the expansion so both
    sides expose exactly the same input occurrences to a later cut. -/
theorem contractResults {g d : Context S N P G} {a c}
    (p : Tree .full h g a) (q : Tree .full h (.bang a :: .bang a :: d) c)
    (legal : reusable g = true) :
    Skeleton.SameResults (Tree.cut (.promote p) (.contract q)).shape
      (Tree.contractReusable g legal (twoUseInteraction (.promote p) (.promote p) q)).tree.shape := by
  rw [Tree.shape_contractReusable]
  simpa only [twoUseInteraction, Tree.shape, Permutation.route_pullFront, doubleCut, flags, List.length_map] using
    promotedContract_results (flags g) p.shape q.shape

/-- Contracting a promoted proof is equivalent at every result candidate
    to supplying its two copies. All extra contractions of captured facts
    and boxes have been discharged, including for initially active operands. -/
theorem contractMember_iff {g d : Context S N P G} {a c} (x : Candidates.Saturated h c)
    (p : Tree .full h g a) (q : Tree .full h (.bang a :: .bang a :: d) c)
    (ap : (Tree.promote p).check = true) (aq : q.check = true) :
    x.predicate (.cut (.promote p) (.contract q)) <->
      x.predicate (twoUseInteraction (.promote p) (.promote p) q) := by
  have legal := (Bool.and_eq_true_iff.mp ap).1
  let both := twoUseInteraction (.promote p) (.promote p) q
  have ab : both.check = true := Bool.and_eq_true_iff.mpr (.intro ap (Bool.and_eq_true_iff.mpr (.intro ap aq)))
  let collapsed := (Tree.contractReusable g legal both).tree
  have ac : collapsed.check = true := (Tree.contractReusable g legal both).acceptance ab
  apply Iff.trans _ (x.contractReusableMember_iff g legal both)
  apply x.sameResultsMember_iff (.cut (.promote p) (.contract q)) collapsed (Bool.and_eq_true_iff.mpr (.intro ap aq)) ac
  exact contractResults p q legal

/-- A contracted consumer is a test exactly when it terminates on two
    copies of each promotable generator. Saturation extends that test to
    arbitrary members of the exponential, including non-introduction proofs. -/
theorem contractTest_iff {a d c} (x : Candidates.Saturated h a)
    (q : Tree .full h (.bang a :: .bang a :: d) c) :
    Candidates.Tests (Candidates.exponential x).predicate (.contract q) <->
      Candidates.CheckedTerminating q /\ forall {g} (p : Tree .full h g a),
        reusable g = true -> x.predicate p -> Terminates (twoUseInteraction (.promote p) (.promote p) q) := by
  constructor
  . intro test
    refine .intro (.intro test.1.1 ((UnarySweep.contract.terminates_iff q).mp test.1.2)) ?_
    intro g p legal member
    have pm := Candidates.exponentialIntro x p legal member
    exact (contractInteraction_iff p q ((Candidates.exponential x).membersTerminate _ pm).1 test.1.1).mp
      (test.2 _ pm)
  . rintro pair
    apply (Candidates.testsClose_iff (Candidates.exponentialSeedTerminates x) (.contract q)).mpr
    refine .intro (.intro pair.1.1 (UnarySweep.contract.terminates q pair.1.2)) ?_
    intro g t seed
    let .intro p hp := seed
    cases hp.1
    have ap := (Candidates.exponentialSeedTerminates x _ (.intro p (.intro rfl hp.2))).1
    exact (contractInteraction_iff p q ap pair.1.1).mpr (pair.2 p hp.2.1 hp.2.2)

end SplitUse
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
