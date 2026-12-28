import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostProgress
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CandidateElimination

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost.MELL
open Value
variable {S : Signature} {N : List (Ty S.arity)}
variable {P G} {h : History S N P G} {xs ys : Context S N P G} {a b c : Formula S N P G}

private theorem bounded (p : Tree .full h xs c) (ap : p.check = true) (hp : Safe p.shape)
    (n : Nat) (hn : Bound (eval p.shape (fun _ => empty)) n) : Acc Next p := by
  apply Acc.intro
  intro q step
  have active := p.shape_active.trans step.1
  have same : q.shape = p.shape.sweep := by rw [step.2, p.shape_sweep ap]
  let .intro safe (.intro b (.intro cost smaller)) := progress p ap hp
  rw [<- same] at safe cost smaller
  cases b with
  | true =>
    have fall : Decreases p.shape q.shape := fun e => (cost e).2 rfl
    let .intro m (.intro lt hm) := fall.strict hn
    exact bounded q (step.accepted ap) safe m hm
  | false =>
    have hm : Bound (eval q.shape (fun _ => empty)) n :=
      fun i hi => hn i ((cost _).1 _ hi)
    have lt := smaller rfl active
    exact bounded q (step.accepted ap) safe n hm
termination_by (n, weight p.shape, routes p.shape)
decreasing_by
  . apply Prod.Lex.right
    cases lt with
    | inl a => exact Prod.Lex.left _ _ a
    | inr a =>
      rw [a.1]
      exact Prod.Lex.right _ a.2
  . exact Prod.Lex.left _ _ lt

/-- Every accepted certificate in the fragment terminates with the
    existing sweep strategy, including arbitrary nested contraction of
    open promotions and impredicative universal instantiation. -/
theorem accessible (p : Tree .full h xs c) (ap : p.check = true) (hp : Safe p.shape) :
    Acc Next p := by
  let .intro n hn := finite p
  exact bounded p ap hp n hn

def eliminateCuts (p : Tree .full h xs c) (ap : p.check = true) (hp : Safe p.shape) :
    {q : Tree .free h xs c // q.check = true /\ q.hasCut = false} :=
  p.eliminateCutsOfAccessible ap (accessible p ap hp)

theorem agreement (p : Tree .full h xs c) (ap : p.check = true) (hp : Safe p.shape) :
    Exists fun n => p.eliminateCutsWithin n = some (eliminateCuts p ap hp) :=
  p.eliminateCutsOfAccessibleAgreement ap _

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost.MELL
