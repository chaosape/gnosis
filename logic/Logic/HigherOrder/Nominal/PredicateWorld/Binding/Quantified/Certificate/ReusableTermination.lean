import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ConstructorTermination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

theorem Tree.weakenReusableTerminates {d c} (g : Context S N P G)
    (ok : reusable g = true) (p : Tree .full h d c) (finite : Terminates p) :
    Terminates (Tree.weakenReusable g ok p).tree := by
  induction g with
  | nil => exact finite
  | cons a gs ih =>
    have legal : reusableFormula a = true /\ reusable gs = true := Bool.and_eq_true_iff.mp ok
    have child := ih legal.2
    unfold Tree.weakenReusable
    cases reusableHead a legal.1 with
    | box b => exact UnarySweep.weaken.terminates _ child
    | fact f => cases f <;> exact (UnarySweep.factL _).terminates _ child

theorem Tree.contractReusableTerminates {d c} (g : Context S N P G)
    (ok : reusable g = true) (p : Tree .full h (g ++ (g ++ d)) c) (finite : Terminates p) :
    Terminates (Tree.contractReusable g ok p).tree := by
  induction g generalizing d with
  | nil => exact finite
  | cons a gs ih =>
    have legal : reusableFormula a = true /\ reusable gs = true := Bool.and_eq_true_iff.mp ok
    unfold Tree.contractReusable
    cases reusableHead a legal.1 with
    | box b =>
      apply (UnarySweep.exchange _).terminates
      apply ih
      apply (UnarySweep.exchange _).terminates
      apply (UnarySweep.exchange _).terminates
      apply UnarySweep.contract.terminates
      exact (UnarySweep.exchange _).terminates p finite
    | fact f =>
      cases f <;>
        apply (UnarySweep.exchange _).terminates <;>
        apply ih <;>
        apply (UnarySweep.exchange _).terminates <;>
        apply (UnarySweep.exchange _).terminates <;>
        apply (UnarySweep.contractFact _).terminates <;>
        exact (UnarySweep.exchange _).terminates p finite

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
