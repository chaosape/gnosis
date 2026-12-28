import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Consumer
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Mode

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- At each cut, evaluate the producer, then the consumer, before routing
    their root interaction. Other rules sweep their premises structurally.
    Newly constructed cuts wait for a later pass. Equality rewriting is
    exposed only by producerCut at a cut boundary, so a sweep never creates
    a cut inside an already cut-free subtree. -/
def Tree.sweep {P G} {h : History S N P G} {g c} (source : Tree .full h g c) :
    {target : Tree .full h g c // source.check = true -> target.check = true} := by
  match source with
  | .id => exact .mk .id (fun ok => ok)
  | .oneR => exact .mk .oneR (fun ok => ok)
  | .topR => exact .mk .topR (fun ok => ok)
  | .zeroL => exact .mk .zeroL (fun ok => ok)
  | .oneL p =>
    let child := p.sweep
    exact .mk (.oneL child.val) child.property
  | .tensorL p =>
    let child := p.sweep
    exact .mk (.tensorL child.val) child.property
  | .lolliR p =>
    let child := p.sweep
    exact .mk (.lolliR child.val) child.property
  | .withL1 p =>
    let child := p.sweep
    exact .mk (.withL1 child.val) child.property
  | .withL2 p =>
    let child := p.sweep
    exact .mk (.withL2 child.val) child.property
  | .plusR1 p =>
    let child := p.sweep
    exact .mk (.plusR1 child.val) child.property
  | .plusR2 p =>
    let child := p.sweep
    exact .mk (.plusR2 child.val) child.property
  | .derelict p =>
    let child := p.sweep
    exact .mk (.derelict child.val) child.property
  | .weaken p =>
    let child := p.sweep
    exact .mk (.weaken child.val) child.property
  | .contract p =>
    let child := p.sweep
    exact .mk (.contract child.val) child.property
  | .allR p =>
    let child := p.sweep
    exact .mk (.allR child.val) child.property
  | .exL p =>
    let child := p.sweep
    exact .mk (.exL child.val) child.property
  | .allPredR p =>
    let child := p.sweep
    exact .mk (.allPredR child.val) child.property
  | .exPredL p =>
    let child := p.sweep
    exact .mk (.exPredL child.val) child.property
  | .blockR p =>
    let child := p.sweep
    exact .mk (.blockR child.val) child.property
  | .blockL p =>
    let child := p.sweep
    exact .mk (.blockL child.val) child.property
  | .exchange side p =>
    let child := p.sweep
    exact .mk (.exchange side child.val) child.property
  | .allL side p =>
    let child := p.sweep
    exact .mk (.allL side child.val) child.property
  | .exR side p =>
    let child := p.sweep
    exact .mk (.exR side child.val) child.property
  | .allPredL side p =>
    let child := p.sweep
    exact .mk (.allPredL side child.val) child.property
  | .exPredR side p =>
    let child := p.sweep
    exact .mk (.exPredR side child.val) child.property
  | .factL side p =>
    let child := p.sweep
    exact .mk (.factL side child.val) child.property
  | .contractFact side p =>
    let child := p.sweep
    exact .mk (.contractFact side child.val) child.property
  | .tensorR p q =>
    let left := p.sweep
    let right := q.sweep
    exact .mk (.tensorR left.val right.val) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun ok => .intro (left.property ok.1) (right.property ok.2))
  | .lolliL p q =>
    let left := p.sweep
    let right := q.sweep
    exact .mk (.lolliL left.val right.val) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun ok => .intro (left.property ok.1) (right.property ok.2))
  | .withR p q =>
    let left := p.sweep
    let right := q.sweep
    exact .mk (.withR left.val right.val) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun ok => .intro (left.property ok.1) (right.property ok.2))
  | .plusL p q =>
    let left := p.sweep
    let right := q.sweep
    exact .mk (.plusL left.val right.val) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun ok => .intro (left.property ok.1) (right.property ok.2))
  | .promote p =>
    let child := p.sweep
    exact .mk (.promote child.val) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun ok => .intro ok.1 (child.property ok.2))
  | .factR side p =>
    let child := p.sweep
    exact .mk (.factR side child.val) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun ok => .intro ok.1 (child.property ok.2))
  | .rewrite side p =>
    let child := p.sweep
    exact .mk (.rewrite side child.val) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun accepted => .intro accepted.1 (child.property accepted.2))
  | .facts side => exact .mk (.facts side) (fun ok => ok)
  | .absurdFacts side => exact .mk (.absurdFacts side) (fun ok => ok)
  | .cut p q =>
    if p.hasCut = true then
      let left := p.sweep
      exact .mk (.cut left.val q) (by
        simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
        exact fun accepted => .intro (left.property accepted.1) accepted.2)
    else if q.hasCut = true then
      let right := q.sweep
      exact .mk (.cut p right.val) (by
        simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
        exact fun accepted => .intro accepted.1 (right.property accepted.2))
    else
      -- A consumer identity is handled by consumerCut, including when
      -- reached recursively. Only a producer identity needs a fast path.
      match p with
      | .id =>
        exact .mk q (by intro ok; simpa only [Tree.check, fullMode, Bool.true_and] using ok)
      | p =>
        let reduced := p.consumerCut q .head
        exact .mk reduced.tree (by
          intro accepted
          apply reduced.acceptance
          simpa only [Tree.check, fullMode, Bool.true_and] using accepted)
termination_by structural source

theorem Tree.sweepAccepted {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (ok : p.check = true) :
    p.sweep.val.check = true := p.sweep.property ok

/-- A finite number of passes, with acceptance and exact indices preserved.
    No claim that some fuel suffices for every accepted input is made. -/
def Tree.reduce {P G} {h : History S N P G} {g c} (fuel : Nat) (source : Tree .full h g c) :
    {target : Tree .full h g c // source.check = true -> target.check = true} :=
  match fuel with
  | 0 => .mk source (fun ok => ok)
  | fuel + 1 =>
    if source.hasCut = false then .mk source (fun ok => ok)
    else
      let first := source.sweep
      let rest := first.val.reduce fuel
      .mk rest.val (fun ok => rest.property (first.property ok))

/-- Once cut-free, the runner stops without further traversal. -/
theorem Tree.reduceCutFree {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (fuel : Nat) (no : p.hasCut = false) :
    (p.reduce fuel).val = p := by
  cases fuel with
  | zero => rfl
  | succ n => rw [reduce, ite_eq_left no]

/-- Bounded runs compose even when the first run stops early. -/
theorem Tree.reduceAdd {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (fuel more : Nat) :
    (p.reduce (fuel + more)).val = ((p.reduce fuel).val.reduce more).val := by
  induction fuel generalizing p with
  | zero => simp only [Nat.zero_add, reduce]
  | succ n ih =>
    cases no : p.hasCut with
    | false =>
      rw [Nat.succ_add, reduce, ite_eq_left no, reduce, ite_eq_left no]
      exact (p.reduceCutFree more no).symm
    | true =>
      have notFree : Not (p.hasCut = false) := by rw [no]; exact Bool.noConfusion
      rw [Nat.succ_add, reduce, ite_eq_right notFree, reduce, ite_eq_right notFree]
      exact ih p.sweep.val

/-- Extra fuel leaves an already cut-free result literally unchanged. This
    is stability after success, not a proof that success is eventually reached. -/
theorem Tree.reduceStable {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (fuel more : Nat)
    (no : (p.reduce fuel).val.hasCut = false) :
    (p.reduce (fuel + more)).val = (p.reduce fuel).val := by
  rw [p.reduceAdd fuel more]
  exact (p.reduce fuel).val.reduceCutFree more no

theorem Tree.reduceAccepted {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (fuel : Nat) (ok : p.check = true) :
    (p.reduce fuel).val.check = true := (p.reduce fuel).property ok

/-- Bounded cut elimination attempt. Success returns checked cut-free data.
    Failure means invalid input or residual cuts, not underivability. -/
def Tree.eliminateCutsWithin {P G} {h : History S N P G} {g c}
    (fuel : Nat) (source : Tree .full h g c) :
    Option {target : Tree .free h g c // target.check = true /\ target.hasCut = false} :=
  if ok : source.check = true then
    let result := source.reduce fuel
    if no : result.val.hasCut = false then
      some (.mk (result.val.reclassify .free) (.intro
        ((result.val.reclassifyCheckOfNoCut .free no).trans (result.property ok))
        ((result.val.reclassifyHasCut .free).trans no)))
    else none
  else none

theorem Tree.eliminateCutsWithinSuccess {P G} {h : History S N P G} {g c}
    (p : Tree .full h g c) (fuel : Nat)
    (q : {target : Tree .free h g c // target.check = true /\ target.hasCut = false})
    (_success : p.eliminateCutsWithin fuel = some q) :
    q.val.check = true /\ q.val.hasCut = false := q.property

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
