import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Termination
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.SweepStability

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- An active producer is evaluated before the consumer or root interaction. -/
theorem Tree.cutLeftStep {g d a c} (p : Tree .full h g a)
    (q : Tree .full h (a :: d) c) (active : p.hasCut = true) :
    Next (.cut p.sweep.val q) (.cut p q) := by
  refine .intro rfl ?_
  simp only [Tree.sweep, dite_eq_left active]

/-- Once the producer is cut-free, the active consumer is evaluated next. -/
theorem Tree.cutRightStep {g d a c} (p : Tree .full h g a)
    (q : Tree .full h (a :: d) c) (left : p.hasCut = false)
    (active : q.hasCut = true) : Next (.cut p q.sweep.val) (.cut p q) := by
  refine .intro rfl ?_
  simp only [Tree.sweep, left, Bool.false_eq_true, dite_false, dite_eq_left active]

/-- Sweeping the producer preserves and reflects termination of the whole
    cut. This equation concerns the actual executable strategy. -/
theorem cutLeftTerminates_iff {g d a c} (p : Tree .full h g a)
    (q : Tree .full h (a :: d) c) :
    Terminates (.cut p.sweep.val q) <-> Terminates (.cut p q) := by
  cases active : p.hasCut with
  | false => rw [p.sweepCutFree active]
  | true => exact nextTerminates_iff (p.cutLeftStep q active)

/-- The consumer equation uses termination of the producer because this
    strategy finishes the producer before evaluating the consumer. -/
theorem cutRightTerminates_iff {g d a c} (p : Tree .full h g a)
    (q : Tree .full h (a :: d) c) (finite : Terminates p) :
    Terminates (.cut p q.sweep.val) <-> Terminates (.cut p q) := by
  have acc := terminatesAccessible p finite
  clear finite
  induction acc with
  | intro p next ih =>
    cases left : p.hasCut with
    | false =>
      cases right : q.hasCut with
      | false => rw [q.sweepCutFree right]
      | true => exact nextTerminates_iff (p.cutRightStep q left right)
    | true =>
      rw [<- cutLeftTerminates_iff p q.sweep.val, <- cutLeftTerminates_iff p q]
      exact ih p.sweep.val (.intro left rfl)

/-- Evaluate a producer for any finite number of passes inside a cut. -/
theorem cutReduceLeftTerminates_iff {g d a c} (p : Tree .full h g a)
    (q : Tree .full h (a :: d) c) (fuel : Nat) :
    Terminates (.cut (p.reduce fuel).val q) <-> Terminates (.cut p q) := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [p.reduceSuccessor fuel, ih]
    exact cutLeftTerminates_iff p q

/-- Evaluate a consumer inside a cut whose producer terminates. -/
theorem cutReduceRightTerminates_iff {g d a c} (p : Tree .full h g a)
    (q : Tree .full h (a :: d) c) (fuel : Nat) (finite : Terminates p) :
    Terminates (.cut p (q.reduce fuel).val) <-> Terminates (.cut p q) := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    rw [q.reduceSuccessor fuel, ih]
    exact cutRightTerminates_iff p q finite

/-- Whole-cut termination also entails termination of its producer. -/
theorem cutProducerTerminates {g d a c} (p : Tree .full h g a)
    (q : Tree .full h (a :: d) c) (finite : Terminates (.cut p q)) : Terminates p := by
  cases finite
  rename_i fuel done
  induction fuel generalizing p with
  | zero => cases done
  | succ fuel ih =>
    cases active : p.hasCut with
    | false => exact terminatesOfCutFree p active
    | true =>
      have rest : ((Tree.cut p.sweep.val q).reduce fuel).val.hasCut = false := by
        rw [Tree.reduceSuccessor] at done
        rw [<- (p.cutLeftStep q active).2] at done
        exact done
      exact (nextTerminates_iff (.intro active rfl)).mp (ih p.sweep.val rest)

/-- Successful whole-cut evaluation cannot skip a divergent consumer. -/
theorem cutConsumerTerminates {g d a c} (p : Tree .full h g a)
    (q : Tree .full h (a :: d) c) (finite : Terminates (.cut p q)) : Terminates q := by
  cases finite
  rename_i fuel done
  induction fuel generalizing p q with
  | zero => cases done
  | succ fuel ih =>
    rw [Tree.reduceSuccessor] at done
    cases left : p.hasCut with
    | true =>
      rw [<- (p.cutLeftStep q left).2] at done
      exact ih p.sweep.val q done
    | false =>
      cases right : q.hasCut with
      | false => exact terminatesOfCutFree q right
      | true =>
        rw [<- (p.cutRightStep q left right).2] at done
        exact (nextTerminates_iff (.intro right rfl)).mp (ih p q.sweep.val done)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
