import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ProducerDescent

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FactTermination
open Skeleton
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

def factDemand : Demand := .mk .fact .id

/-- The eliminator itself records that the selected input is a fact.
    This information survives the exchanges inserted by the runner. -/
def AtFact : Skeleton -> Nat -> Prop
  | .exchange r q, i => AtFact q (r.pull i).1
  | .promote bs _, i => Focus.reuseDemand bs[i]? = factDemand
  | .facts _, _ => True
  | .factL _, i | .contractFact _, i => i = 0
  | .rewrite n _, i | .absurdFacts n _, i => i < n
  | _, _ => False

private theorem inPrefix (fs : List (Equational.Fact S N G)) {g : Context S N P G} {a d}
    (i : Focus a (fs.map Formula.fact ++ g) d) (lt : i.index < fs.length) : demand a = factDemand := by
  have pos := i.split_index (fs.map Formula.fact) g
  generalize i.split (fs.map Formula.fact) g = choice at pos
  cases choice with
  | left j =>
    cases j.unmap Formula.fact _ with
    | found _ eq => rw [<- eq, demand_fact]; rfl
  | right j => simp only [Focus.Split.locate, List.length_map] at pos; omega

theorem factAt {g c} (q : Tree .full h g c) :
    forall {a d} (i : Focus a g d), q.check = true -> AtFact q.shape i.index -> demand a = factDemand := by
  induction q <;> intro a d i ok atFact <;> try contradiction
  case exchange r q ih =>
    change AtFact q.shape (r.route.pull i.index).1 at atFact
    rw [r.route_pull i] at atFact
    exact ih _ ok atFact
  case promote => exact (i.demand_flags (Bool.and_eq_true_iff.mp ok).1).symm.trans atFact
  case facts =>
    cases i.unmap Formula.fact _ with
    | found _ eq => rw [<- eq, demand_fact]; rfl
  case rewrite => exact inPrefix _ i atFact
  case absurdFacts => exact inPrefix _ i atFact
  all_goals
    cases i with
    | head => exact demand_fact _
    | tail j => cases atFact

/-- Pure-prefix consumers may splice, contract or discard evidence.
    A promotion may delegate when the producer has no reusable tags. -/
structure Requests (test : Skeleton -> Skeleton -> Prop) (v : Skeleton) : Prop where
  splice : forall (build : Nat -> Skeleton) n i,
    (forall k, (build k).active = false) -> AtFact (build n) i ->
    (Skeleton.pure v build n i).AllCuts test
  copy : forall q : Skeleton, q.active = false -> (duplicateFact v q).AllCuts test
  box : forall (bs : List Bool) (q : Skeleton) i, q.active = false ->
    Focus.reuseDemand bs[i]? = factDemand -> (consume v (.promote bs q) i).AllCuts test

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FactTermination
