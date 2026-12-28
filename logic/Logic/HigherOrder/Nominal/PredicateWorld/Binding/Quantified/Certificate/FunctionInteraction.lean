import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ExchangeMembership
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ImplicationCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ExponentialCandidates

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

namespace FunctionInteraction
open Skeleton

private theorem right : SweepWrapper lolliR := .mk (fun _ => rfl) (fun _ => rfl)
private theorem left : SweepPair lolliL := .mk (fun _ _ => rfl) (fun _ _ => rfl)

private theorem widthOfEvaluation {g a} (t : Tree .full h g a) (ok : t.check = true)
    {r : Skeleton} (e : t.shape.Evaluates r) : r.width = g.length := by
  let .intro z hz := t.evaluates_of_terminates ok (t.terminates_of_evaluates ok e)
  rw [e.unique hz.1, hz.2]

/-- The principal application equation keeps the exact exchange needed
    to address further substitutions into the argument and the captures. -/
theorem applicationResults {g d e a b c}
    (body : Tree .full h (a :: g) b) (arg : Tree .full h d a) (k : Tree .full h (b :: e) c)
    (ab : body.check = true) (aa : arg.check = true) :
    SameResults (Tree.cut (.lolliR body) (.lolliL arg k)).shape
      (Tree.exchange ((Permutation.appendComm d g).appendRight e) (.cut (.cut arg body) k)).shape := by
  simp only [Tree.shape, Permutation.route_right, Permutation.route_comm]
  let wrap : SweepWrapper (exchange (.swapBlocks d.length g.length)) :=
    .mk (fun _ => rfl) (fun _ => rfl)
  have compare {b0 a0 k0 : Skeleton} (eb : body.shape.Evaluates b0)
      (ea : arg.shape.Evaluates a0) (ek : k.shape.Evaluates k0) :
      SameResults (cut (.lolliR body.shape) (.lolliL arg.shape k.shape))
        (exchange (.swapBlocks d.length g.length) (cut (cut arg.shape body.shape) k.shape)) := by
    intro z
    rw [evaluates_cut_iff (right.eval eb) (left.eval ea ek) z]
    change (exchange (.swapBlocks a0.width (b0.width - 1)) (cut (cut a0 b0) k0)).Evaluates z <-> _
    rw [widthOfEvaluation arg aa ea, widthOfEvaluation body ab eb, List.length_cons, Nat.add_sub_cancel]
    exact (wrap.congr ((ea.sameResults.cut eb.sameResults).cut ek.sameResults) z).symm
  intro z
  constructor
  . intro done
    let .intro _ (.intro _ ch) := done.cut_inputs
    let .intro _ eb := right.invert ch.1
    let .intro _ (.intro _ pair) := left.invert ch.2
    exact (compare eb.1 pair.1 pair.2.1 z).mp done
  . intro done
    let .intro _ inner := done.exchange_inv
    let .intro _ (.intro _ ch) := inner.1.cut_inputs
    let .intro _ (.intro _ abody) := ch.1.cut_inputs
    exact (compare abody.2 abody.1 ch.2 z).mpr done

/-- Observe the result in any saturated candidate after the principal
    application. Reducing the operands preserves their context widths, so
    the same permutation of captured assumptions works in both runs. -/
theorem applicationMember_iff {g d e a b c} (x : Candidates.Saturated h c)
    (body : Tree .full h (a :: g) b) (arg : Tree .full h d a) (k : Tree .full h (b :: e) c)
    (ab : body.check = true) (aa : arg.check = true) (ak : k.check = true) :
    x.predicate (.cut (.lolliR body) (.lolliL arg k)) <-> x.predicate (.cut (.cut arg body) k) := by
  let perm := (Permutation.appendComm d g).appendRight e
  apply Iff.trans _ (x.exchangeMember_iff perm (.cut (.cut arg body) k))
  apply x.sameResultsMember_iff
  . exact Bool.and_eq_true_iff.mpr (.intro ab (Bool.and_eq_true_iff.mpr (.intro aa ak)))
  . simp [Tree.check, fullMode, ab, aa, ak]
  exact applicationResults body arg k ab aa

/-- A derelicted promotion has the same observable result as cutting its
    body directly into the continuation, including under further tests. -/
theorem derelictionMember_iff {g d a c} (x : Candidates.Saturated h c)
    (body : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (legal : reusable g = true) (ab : body.check = true) (aq : q.check = true) :
    x.predicate (.cut (.promote body) (.derelict q)) <-> x.predicate (.cut body q) := by
  apply x.sameResultsMember_iff
  . simp [Tree.check, fullMode, legal, ab, aq]
  . exact Bool.and_eq_true_iff.mpr (.intro ab aq)
  let box : SweepWrapper (promote (flags g)) := .mk (fun _ => rfl) (fun _ => rfl)
  let der : SweepWrapper derelict := .mk (fun _ => rfl) (fun _ => rfl)
  have compare {b0 q0} (eb : body.shape.Evaluates b0) (eq : q.shape.Evaluates q0) (z : Skeleton) :
      (cut (.promote (flags g) body.shape) (.derelict q.shape)).Evaluates z <->
        (cut body.shape q.shape).Evaluates z :=
    (evaluates_cut_iff (box.eval eb) (der.eval eq) z).trans ((eb.sameResults.cut eq.sameResults) z).symm
  intro z
  constructor
  . intro e
    let .intro _ (.intro _ pair) := e.cut_inputs
    let .intro _ eb := box.invert pair.1
    let .intro _ eq := der.invert pair.2
    exact (compare eb.1 eq.1 z).mp e
  . intro e
    let .intro _ (.intro _ pair) := e.cut_inputs
    exact (compare pair.1 pair.2 z).mpr e

private theorem membership_iff_terminates {g c} (p : Tree .full h g c) (accepted : p.check = true) :
    (Candidates.terminatingCandidate h c).predicate p <-> Terminates p :=
  .intro And.right (fun t => .intro accepted t)

theorem application_iff {g d e a b c} (body : Tree .full h (a :: g) b)
    (arg : Tree .full h d a) (k : Tree .full h (b :: e) c)
    (ab : body.check = true) (aa : arg.check = true) (ak : k.check = true) :
    Terminates (.cut (.lolliR body) (.lolliL arg k)) <-> Terminates (.cut (.cut arg body) k) := by
  rw [<- membership_iff_terminates _ (by simp [Tree.check, fullMode, ab, aa, ak]),
    <- membership_iff_terminates _ (by simp [Tree.check, fullMode, ab, aa, ak])]
  exact applicationMember_iff _ body arg k ab aa ak

theorem dereliction_iff {g d a c} (body : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (legal : reusable g = true) (ab : body.check = true) (aq : q.check = true) :
    Terminates (.cut (.promote body) (.derelict q)) <-> Terminates (.cut body q) := by
  rw [<- membership_iff_terminates _ (by simp [Tree.check, fullMode, legal, ab, aq]),
    <- membership_iff_terminates _ (by simp [Tree.check, fullMode, ab, aq])]
  exact derelictionMember_iff _ body q legal ab aq

end FunctionInteraction

namespace Candidates

/-- Application followed by a reducible continuation preserves the target
    candidate. The body, argument and continuation may all start with cuts. -/
theorem applicationMember {g d e a b c} (x : Saturated h a) (y : Saturated h b) (z : Saturated h c)
    (body : Tree .full h (a :: g) b) (arg : Tree .full h d a) (k : Tree .full h (b :: e) c)
    (fn : FunctionBody x y body) (am : x.predicate arg) (cont : FunctionBody y z k) :
    z.predicate (.cut (.lolliR body) (.lolliL arg k)) :=
  (FunctionInteraction.applicationMember_iff z body arg k fn.1 (x.membersTerminate _ am).1 cont.1).mpr
    (cont.2 _ (fn.2 _ am))

/-- Invert a saturated function member on a lambda. This recovers the
    action on every domain member, even when the domain is a predicate parameter. -/
theorem lambdaMember_iff {g a b} (x : Saturated h a) (y : Saturated h b)
    (body : Tree .full h (a :: g) b) :
    (implication x y).predicate (.lolliR body) <-> FunctionBody x y body := by
  refine .intro ?_ (implicationIntro x y body)
  intro member
  have ab := ((implication x y).membersTerminate _ member).1
  refine .intro ab ?_
  intro _ arg am
  have aa := (x.membersTerminate arg am).1
  refine y.closed _ (.intro (Bool.and_eq_true_iff.mpr (.intro aa ab)) ?_)
  intro _ _ k test
  exact (FunctionInteraction.application_iff body arg k ab aa test.1.1).mp
    ((implicationTest x y arg k am test).2 _ member)

/-- Promotion membership reflects both the check on the assumptions and
    membership of its body in the original candidate. -/
theorem promotionMember_iff {g a} (x : Saturated h a) (body : Tree .full h g a) :
    (exponential x).predicate (.promote body) <-> reusable g = true /\ x.predicate body := by
  refine .intro ?_ (fun pair => exponentialIntro x body pair.1 pair.2)
  intro member
  have ok := Bool.and_eq_true_iff.mp ((exponential x).membersTerminate _ member).1
  refine .intro ok.1 (x.closed _ (.intro ok.2 ?_))
  intro _ _ q test
  exact (FunctionInteraction.dereliction_iff body q ok.1 ok.2 test.1.1).mp
    ((exponentialDerelictTest x q test).2 _ member)

end Candidates
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
