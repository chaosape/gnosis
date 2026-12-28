import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ExchangeMembership
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FunctionInteraction
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.SplitUse

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

namespace Candidates

theorem FunctionBody.reduce {g a b} (x : Saturated h a) (y : Saturated h b)
    (body : Tree .full h (a :: g) b) (fn : FunctionBody x y body) (n : Nat) :
    FunctionBody x y (body.reduce n).val := by
  refine .intro (body.reduceAccepted n fn.1) ?_
  intro _ p pm
  have app := fn.2 p pm
  exact (y.cutReduceRightMember_iff p body n (y.membersTerminate _ app).1 (x.membersTerminate p pm).2).mpr app

end Candidates

namespace IteratedApplication
open Skeleton

/-- Use the inner copy on the argument first. The outer invocation receives
    the returned value. The order is expressed by an exchange of occurrences. -/
def twice {d e a c} (arg : Tree .full h d a) (k : Tree .full h (a :: e) c) :
    Tree .full h (.bang (.lolli a a) :: .bang (.lolli a a) :: ((d ++ []) ++ e)) c :=
  .exchange (.swap _ _ _) (.derelict (.lolliL (.derelict (.lolliL arg .id)) k))

private def box (bs : List Bool) (b : Skeleton) := promote bs (.lolliR b)
private def continuation (arg k : Skeleton) :=
  exchange .swap (derelict (lolliL (derelict (lolliL arg .id)) k))
private def pendingCall (n : Nat) (x k : Skeleton) :=
  exchange (.front n) (exchange (.reverse (.front n)) (lolliL x k))
private def waiting (n : Nat) (x k : Skeleton) :=
  exchange .nil (exchange (.reverse (.front n)) (derelict (pendingCall n x k)))

private theorem under_nil (n : Nat) : Route.under n .nil = .nil := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Route.under, ih]; rfl

private theorem reverse_front_at (n : Nat) : ((Route.front n).reverse.pull n).1 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Route.front, Route.reverse, Route.reverse_keep, Route.pull, Route.pull_keep_succ, ih]

private def residual (n : Nat) (r : Route) (i : Nat) := Route.under n (r.pull i).2

private theorem first (bs : List Bool) (n : Nat) (b arg k : Skeleton) (width : b.width = n + 1) :
    (box bs b).interact (continuation arg k) =
      waiting n (.cut (.lolliR b) (.lolliL arg .id)) k := by
  simp [box, continuation, waiting, pendingCall, interact, Skeleton.consume.eq_def, Skeleton.produce,
    Skeleton.principal, Route.pull, under_nil, Skeleton.width, width]

private theorem waiting_eval {p z : Skeleton} (e : p.Evaluates z) (n : Nat) (k : Skeleton)
    (fk : k.active = false) : (waiting n p k).Evaluates (waiting n z k) := by
  have op : SweepWrapper (fun t => lolliL t k) :=
    .mk (fun t => by change (t.active || k.active) = t.active; rw [fk, Bool.or_false])
      (fun _ => congrArg _ (sweep_inactive fk))
  have der : SweepWrapper derelict := .mk (fun _ => rfl) (fun _ => rfl)
  exact ((der.eval (((op.eval e).exchange _).exchange _)).exchange _).exchange _

private theorem second (bs : List Bool) (n : Nat) (b x k : Skeleton) (width : b.width = n + 1) :
    (box bs b).interact (exchange (.front n) (waiting n x k)) =
      exchange (residual n (.front n) 0) (exchange .nil (exchange (residual n (.reverse (.front n)) n)
        (.cut (.lolliR b) (pendingCall n x k)))) := by
  simp only [box, waiting, interact, Skeleton.consume.eq_def, Skeleton.produce, Skeleton.principal,
    Route.pull, Route.front_at_zero, reverse_front_at, residual, under_nil, Skeleton.width, width,
    Nat.add_sub_cancel]

private theorem applyShape (n : Nat) (b x k : Skeleton) (width : b.width = n + 1) :
    (lolliR b).interact (pendingCall n x k) =
      exchange (residual n (.front n) 0) (exchange (residual n (.reverse (.front n)) n)
        (exchange (.swapBlocks x.width n) (.cut (.cut x b) k))) := by
  simp only [pendingCall, interact, Skeleton.consume.eq_def, Skeleton.produce, Skeleton.principal,
    Route.front_at_zero, reverse_front_at, residual, Skeleton.width, width, Nat.add_sub_cancel]

private theorem freeMember {g a c d e} (x : Candidates.Saturated h a) (y : Candidates.Saturated h c)
    (body : Tree .full h (a :: g) a) (arg : Tree .full h d a) (k : Tree .full h (a :: e) c)
    (legal : reusable g = true) (fn : Candidates.FunctionBody x x body) (member : x.predicate arg) (act : Candidates.FunctionBody x y k)
    (fb : body.hasCut = false) (fa : arg.hasCut = false) (fk : k.hasCut = false) :
    y.predicate (.cut (.promote (.lolliR body)) (.contract (twice arg k))) := by
  let application := Tree.cut (.lolliR body) (.lolliL arg .id)
  have firstMember := Candidates.applicationMember x x x body arg .id fn member
    (.intro rfl (fun p m => x.rightIdentityMember p m))
  have appRun : Candidates.CheckedTerminating application := x.membersTerminate _ firstMember
  let .intro fuel done := appRun.2
  let answer := (application.reduce fuel).val
  have am : x.predicate answer := (x.reduceMember_iff application fuel appRun.1).mpr firstMember
  let last := Tree.cut (Tree.cut answer body) k
  have lastMember : y.predicate last := act.2 _ (fn.2 answer am)
  let .intro stop doneLast := (y.membersTerminate last lastMember).2
  let output := (last.reduce stop).val
  have outMember : y.predicate output := (y.reduceMember_iff last stop (y.membersTerminate _ lastMember).1).mpr lastMember
  have finalRun : last.shape.Evaluates output.shape :=
    .intro stop (.intro (last.shape_reduce stop (y.membersTerminate _ lastMember).1).symm
      (output.shape_active.trans doneLast))
  have width : body.shape.width = g.length + 1 := body.shape_width
  have boxFree : (box (flags g) body.shape).active = false := body.shape_active.trans fb
  have argFree := arg.shape_active.trans fa
  have kFree := k.shape_active.trans fk
  have contFree : (continuation arg.shape k.shape).active = false := by
    simp only [continuation, Skeleton.active, argFree, kFree, Bool.or_self]
  have ea : application.shape.Evaluates answer.shape :=
    .intro fuel (.intro (application.shape_reduce fuel appRun.1).symm (answer.shape_active.trans done))
  have inner := (evaluates_cut_iff (.done boxFree) (.done contFree) _).mpr (by
    rw [first _ _ _ _ _ width]
    exact waiting_eval ea _ _ kFree)
  have wk : (pendingCall g.length answer.shape k.shape).active = false :=
    Bool.or_eq_false_iff.mpr (.intro (answer.shape_active.trans done) kFree)
  have applied := (evaluates_cut_iff
    (Evaluates.done (show (lolliR body.shape).active = false from body.shape_active.trans fb))
    (.done wk) _).mpr (by
      rw [applyShape _ _ _ _ width]
      exact ((finalRun.exchange _).exchange _).exchange _)
  have combined := (evaluates_cut_iff (.done boxFree) (inner.exchange (.front g.length)) _).mpr (by
    rw [second _ _ _ _ _ width]
    exact ((applied.exchange _).exchange _).exchange _)
  have boxOk : (Tree.promote (.lolliR body)).check = true := Bool.and_eq_true_iff.mpr (.intro legal fn.1)
  have argOk := (x.membersTerminate arg member).1
  have qOk : (twice arg k).check = true := by simp [twice, Tree.check, argOk, act.1]
  let both := twoUseInteraction (.promote (.lolliR body)) (.promote (.lolliR body)) (twice arg k)
  have bothOk : both.check = true := Bool.and_eq_true_iff.mpr (.intro boxOk (Bool.and_eq_true_iff.mpr (.intro boxOk qOk)))
  apply (SplitUse.contractMember_iff y _ _ boxOk qOk).mpr
  let .intro finish run := combined
  apply (y.reduceMember_iff both finish bothOk).mp
  apply y.member_of_exchanges output _ (both.reduceAccepted finish bothOk) _ outMember
  rw [both.shape_reduce finish bothOk]
  simp only [both, twoUseInteraction, twice, Tree.shape, Permutation.route_pullFront, Permutation.route]
  change Candidates.Exchanges output.shape ((Skeleton.cut (box (flags g) body.shape)
    (.exchange (.front g.length) (.cut (box (flags g) body.shape) (continuation arg.shape k.shape)))).run finish)
  rw [run.1]
  repeat' apply Candidates.Exchanges.wrap
  exact .same

private theorem twice_reduce {d e a c} (arg : Tree .full h d a) (k : Tree .full h (a :: e) c) (n : Nat) :
    ((twice arg k).reduce n).val = twice (arg.reduce n).val (k.reduce n).val := by
  induction n generalizing arg k with
  | zero => rfl
  | succ n ih =>
    rw [Tree.reduceSuccessor, show (twice arg k).sweep.val = twice arg.sweep.val k.sweep.val from rfl,
      ih, arg.reduceSuccessor, k.reduceSuccessor]

/-- A contracted endomorphism with any reusable capture context is applied to its own first result.
    Body, argument and continuation may start with cuts. The function-body
    hypothesis quantifies over every member, including open arguments. -/
theorem member {g a c d e} (x : Candidates.Saturated h a) (y : Candidates.Saturated h c)
    (body : Tree .full h (a :: g) a) (arg : Tree .full h d a) (k : Tree .full h (a :: e) c)
    (legal : reusable g = true) (fn : Candidates.FunctionBody x x body) (member : x.predicate arg) (act : Candidates.FunctionBody x y k) :
    y.predicate (.cut (.promote (.lolliR body)) (.contract (twice arg k))) := by
  let .intro n fb := (Candidates.functionBodyTerminates x x body fn).2
  have f0 := Candidates.FunctionBody.reduce x x body fn n
  have argumentRun := x.membersTerminate _ member
  have consumerDone : Terminates (twice arg k) := by
    apply (UnarySweep.exchange _).terminates
    apply UnarySweep.derelict.terminates
    apply BinarySweep.lolliL.terminates _ _ _ (Candidates.functionBodyTerminates x y k act).2
    apply UnarySweep.derelict.terminates
    exact BinarySweep.lolliL.terminates _ _ argumentRun.2 (terminatesOfCutFree .id rfl)
  let .intro m both := consumerDone
  rw [twice_reduce] at both
  have free := Bool.or_eq_false_iff.mp both
  have fa := (Bool.or_eq_false_iff.mp free.1).1
  have entry := freeMember x y (body.reduce n).val (arg.reduce m).val (k.reduce m).val legal f0
    ((x.reduceMember_iff arg m argumentRun.1).mpr member) (Candidates.FunctionBody.reduce x y k act m) fb fa free.2
  have boxOk : (Tree.promote (.lolliR body)).check = true := Bool.and_eq_true_iff.mpr (.intro legal fn.1)
  have qOk : (Tree.contract (twice arg k)).check = true := by simp [Tree.check, twice, argumentRun.1, act.1]
  apply (y.cutReduceLeftMember_iff _ _ n boxOk qOk).mp
  rw [show ((Tree.promote (.lolliR body)).reduce n).val = .promote (.lolliR (body.reduce n).val) from
    (UnarySweep.promote.reduce (.lolliR body) n).trans (congrArg Tree.promote (UnarySweep.lolliR.reduce body n))]
  apply (y.cutReduceRightMember_iff (.promote (.lolliR (body.reduce n).val)) (.contract (twice arg k)) m (by
    simp only [Tree.check, fullMode, Bool.true_and, legal, body.reduceAccepted n fn.1, twice, argumentRun.1, act.1])
    (terminatesOfCutFree (.promote (.lolliR (body.reduce n).val)) fb)).mp
  rw [show ((Tree.contract (twice arg k)).reduce m).val = .contract (twice (arg.reduce m).val (k.reduce m).val) from
    (UnarySweep.contract.reduce _ m).trans (congrArg Tree.contract (twice_reduce _ _ m))]
  exact entry

theorem terminates {g a c d e} (x : Candidates.Saturated h a)
    (body : Tree .full h (a :: g) a) (arg : Tree .full h d a) (k : Tree .full h (a :: e) c)
    (legal : reusable g = true) (fn : Candidates.FunctionBody x x body)
    (am : x.predicate arg) (test : Candidates.Tests x.predicate k) :
    Terminates (.cut (.promote (.lolliR body)) (.contract (twice arg k))) :=
  (member x (Candidates.terminatingCandidate h c) body arg k legal fn am
    (.intro test.1.1 (fun p pm => .intro (Bool.and_eq_true_iff.mpr (.intro (x.membersTerminate _ pm).1 test.1.1))
      (test.2 p pm)))).2

/-- The only function-side hypothesis is membership at the boxed function
    type. Both the callable action and the capture check follow by inversion. -/
theorem boxedFunctionMember {g a c d e} (x : Candidates.Saturated h a) (y : Candidates.Saturated h c)
    (body : Tree .full h (a :: g) a) (arg : Tree .full h d a) (k : Tree .full h (a :: e) c)
    (boxed : (Candidates.exponential (Candidates.implication x x)).predicate (.promote (.lolliR body)))
    (am : x.predicate arg) (act : Candidates.FunctionBody x y k) :
    y.predicate (.cut (.promote (.lolliR body)) (.contract (twice arg k))) := by
  have inner := (Candidates.promotionMember_iff _ _).mp boxed
  exact member x y body arg k inner.1 ((Candidates.lambdaMember_iff x x body).mp inner.2) am act

end IteratedApplication
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
