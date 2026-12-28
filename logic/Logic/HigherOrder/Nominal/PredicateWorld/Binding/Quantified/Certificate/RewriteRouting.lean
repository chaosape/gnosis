import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FactDemand
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteDescent

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteDescent
open Skeleton ProducerDescent FactTermination
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

private def ctx {g a} (_ : Tree .full h g a) := g

private theorem rename {Q} (a : Formula S N P G) (r : Renaming P Q) :
    demand (a.rename r) = demand a := by
  cases a <;> try rfl
  case fixed b => cases b <;> rfl

/-- A rewrite delegated to the producer uses the demand at the selected
    occurrence. The residual consumer can be exchanged, but has no cuts.
    This also applies when exposure creates internal cuts. -/
def Handles (test : Skeleton -> Skeleton -> Prop) (n : Nat) (t : Skeleton) (d : Demand) :=
  forall q : Skeleton, q.active = false -> (cut (expose d n t) q).AllCuts test

def unitDemand : Demand := .mk .same (.oneL .oneR)

/-- A rewrite, a producer of one, and a fact producer can use the same
    traversal. Their obligations differ at the selected eliminator. -/
inductive Dispatch (test : Skeleton -> Skeleton -> Prop) : Skeleton -> Demand -> Prop where
  | fact {v} : Requests test v -> Dispatch test v factDemand
  | cast {n t d} : Handles test n t d -> Dispatch test (.rewrite n t) d
  | unit {v} : (forall r : Skeleton, r.active = false ->
      (produce unitDemand v (.oneL r)).AllCuts test) -> Dispatch test v unitDemand

private theorem Dispatch.other {test v d} (step : Dispatch test v d) (ne : Not (d = unitDemand))
    (nf : Not (d = factDemand)) :
    Exists fun n => Exists fun t => v = .rewrite n t /\ Handles test n t d := by
  cases step with
  | cast run => exact .intro _ (.intro _ (.intro rfl run))
  | unit => exact (ne rfl).elim
  | fact => exact (nf rfl).elim

private theorem Dispatch.left {test v d} (step : Dispatch test v d) (q : Skeleton)
    (free : q.active = false) (ne : Not (d = unitDemand))
    (nf : Not (d = factDemand)) : (produce d v q).AllCuts test := by
  let .intro n (.intro t (.intro shape run)) := step.other ne nf
  subst v
  exact run q free

private theorem Dispatch.unitLeft {test v} (step : Dispatch test v unitDemand) (r : Skeleton)
    (free : r.active = false) : (produce unitDemand v (.oneL r)).AllCuts test := by
  cases step with
  | cast run => exact run _ free
  | unit run => exact run r free

private theorem Dispatch.requests {test v} (step : Dispatch test v factDemand) : Requests test v := by
  cases step with
  | fact run => exact run
  | cast run =>
    constructor
    . intro build n i free _
      exact run _ (free n)
    . intro q free
      exact run _ free
    . intro bs q i free same
      rw [consume.eq_def]
      simp only [reusableTags, same]
      exact run _ free

private theorem Dispatch.box {test v} {bs : List Bool} (i : Nat) (step : Dispatch test v (Focus.reuseDemand bs[i]?))
    (q : Skeleton) (fq : q.active = false) :
    (consume v (.promote bs q) i).AllCuts test := by
  by_cases fact : Focus.reuseDemand bs[i]? = factDemand
  . rw [fact] at step
    exact step.requests.box bs q i fq fact
  let .intro n (.intro t (.intro shape run)) := step.other (by
    unfold Focus.reuseDemand; split <;> intro bad <;> cases bad) fact
  subst v
  rw [consume.eq_def]
  simp only [reusableTags]
  exact run _ fq

set_option maxHeartbeats 2000000 in
theorem routeSelected (test : Skeleton -> Skeleton -> Prop) (v : Skeleton) (ft : v.active = false)
    {g c} (p : Tree .full h g c) :
    forall {a rest} (i : Focus a g rest), Dispatch test v (demand a) -> p.check = true -> p.hasCut = false ->
    (consume v p.shape i.index).AllCuts test := by
  induction p <;> intro a rest i step ok free
  case cut => cases free
  case id => exact allCuts_of_inactive ft _
  case oneR => cases i
  case topR => trivial
  case facts =>
    cases i.unmap Formula.fact _ with
    | found f same =>
      rw [<- same, demand_fact] at step
      exact step.requests.splice Skeleton.facts _ _ (fun _ => rfl) trivial
  case exchange r p ih =>
    rw [Tree.shape, consume.eq_def]
    dsimp only
    rw [r.route_pull i]
    exact ih _ step ok free
  case zeroL =>
    cases i with
    | head => exact step.left _ rfl (fun bad => by cases bad) (fun bad => by cases bad)
    | tail j => trivial
  case absurdFacts =>
    rename_i fs g _ _
    rw [Tree.shape, consume.eq_def]
    dsimp only
    split
    . rename_i lt
      have pos := i.split_index (fs.map Formula.fact) g
      generalize i.split (fs.map Formula.fact) g = choice at pos
      cases choice with
      | left j =>
        cases j.unmap Formula.fact _ with
        | found f eq =>
          rw [<- eq, demand_fact] at step
          exact step.requests.splice (fun k => .absurdFacts k _) _ _ (fun _ => rfl) lt
      | right j => simp only [Focus.Split.locate, List.length_map] at pos; omega
    . trivial
  case lolliR p ih => exact ih (.tail i) step ok free
  case promote p ih =>
    rw [<- i.demand_flags (Bool.and_eq_true_iff.mp ok).1] at step
    exact Dispatch.box i.index step p.shape (p.shape_active.trans free)
  case withR p q l r =>
    let .intro left right := Bool.and_eq_true_iff.mp ok
    let .intro lp rp := Bool.or_eq_false_iff.mp free
    exact .intro (l i step left lp) (r i step right rp)
  case plusL p q l r =>
    cases i with
    | head => exact step.left _ ((Tree.plusL p q).shape_active.trans free) (fun bad => by cases bad) (fun bad => by cases bad)
    | tail j =>
      let .intro left right := Bool.and_eq_true_iff.mp ok
      let .intro lp rp := Bool.or_eq_false_iff.mp free
      exact .intro (l (.tail j) step left lp) (r (.tail j) step right rp)
  case tensorR p q l r =>
    let .intro left right := Bool.and_eq_true_iff.mp ok
    let .intro lp rp := Bool.or_eq_false_iff.mp free
    have pos := i.split_index (ctx p) (ctx q)
    rw [Tree.shape, consume.eq_def]
    dsimp only
    rw [Tree.shape_width]
    generalize i.split (ctx p) (ctx q) = choice at pos
    cases choice with
    | left j =>
      erw [show i.index = j.index from pos.symm, ite_eq_left j.index_lt]
      exact .intro (l j step left lp) (allCuts_of_inactive (q.shape_active.trans rp) _)
    | right j =>
      erw [show i.index = (ctx p).length + j.index from pos.symm,
        ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]
      exact .intro (allCuts_of_inactive (p.shape_active.trans lp) _) (r j step right rp)
  case lolliL p q l r =>
    cases i with
    | head => exact step.left _ ((Tree.lolliL p q).shape_active.trans free) (fun bad => by cases bad) (fun bad => by cases bad)
    | tail j =>
      let .intro left right := Bool.and_eq_true_iff.mp ok
      let .intro lp rp := Bool.or_eq_false_iff.mp free
      have pos := j.split_index (ctx p) (ctx q).tail
      rw [Tree.shape, Focus.index, consume.eq_def]
      dsimp only
      rw [Tree.shape_width]
      generalize j.split (ctx p) (ctx q).tail = choice at pos
      cases choice with
      | left k =>
        erw [show j.index = k.index from pos.symm, ite_eq_left k.index_lt]
        exact .intro (l k step left lp) (allCuts_of_inactive (q.shape_active.trans rp) _)
      | right k =>
        erw [show j.index = (ctx p).length + k.index from pos.symm,
          ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]
        exact .intro (allCuts_of_inactive (p.shape_active.trans lp) _) (r (.tail k) step right rp)
  case oneL p ih =>
    cases i with
    | head => exact step.unitLeft _ (p.shape_active.trans free)
    | tail j => exact ih j step ok free
  case contractFact f p ih =>
    cases i with
    | head =>
      rw [demand_fact] at step
      exact step.requests.copy _ (p.shape_active.trans free)
    | tail j => exact ih (.tail (.tail j)) step ok free
  case factL f p ih =>
    cases i with
    | head =>
      rw [demand_fact] at step
      apply step.requests.splice (fun k => weakenList (List.replicate k false) p.shape) 1 0 _ rfl
      intro k
      exact (weaker k p.shape).1.trans (p.shape_active.trans free)
    | tail j => exact ih j step ok free
  case factR _ p ih => exact ih i step (Bool.and_eq_true_iff.mp ok).2 free
  case rewrite =>
    rename_i fs g a b e p ih
    have pos := i.split_index (fs.map Formula.fact) g
    rw [Tree.shape, consume.eq_def]
    dsimp only
    generalize i.split (fs.map Formula.fact) g = choice at pos
    cases choice with
    | left j =>
      have lt : i.index < fs.length := by
        rw [show i.index = j.index from pos.symm]
        simpa using j.index_lt
      rw [ite_eq_left lt]
      cases j.unmap Formula.fact _ with
      | found f eq =>
        rw [<- eq, demand_fact] at step
        exact step.requests.splice (fun k => .rewrite k p.shape) _ _ (fun _ => p.shape_active.trans free) lt
    | right j =>
      simp only [Focus.Split.locate, List.length_map] at pos
      rw [<- pos, ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]
      exact ih j step (Bool.and_eq_true_iff.mp ok).2 free
  case allR p ih =>
    rename_i s _ _ _
    have sub := ih (i.map (Formula.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s)))
      (by rw [demand_substitute]; exact step) ok free
    erw [Focus.index_map] at sub
    exact sub
  case allPredR p ih =>
    rename_i k _ _ _
    have sub := ih (i.map (Formula.rename (Q := k :: _) (fun j => .there j)))
      (by rw [rename]; exact step) ok free
    erw [Focus.index_map] at sub
    exact sub
  case exL p ih =>
    rename_i s _ _ _ _
    cases i with
    | head => exact step.left _ (p.shape_active.trans free) (fun bad => by cases bad) (fun bad => by cases bad)
    | tail j =>
      have sub := ih (.tail (j.map (Formula.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))))
        (by rw [demand_substitute]; exact step) ok free
      erw [Focus.index, Focus.index_map] at sub
      exact sub
  case exPredL p ih =>
    rename_i k _ _ _ _
    cases i with
    | head => exact step.left _ (p.shape_active.trans free) (fun bad => by cases bad) (fun bad => by cases bad)
    | tail j =>
      have sub := ih (.tail (j.map (Formula.rename (Q := k :: _) (fun u => .there u))))
        (by rw [rename]; exact step) ok free
      erw [Focus.index, Focus.index_map] at sub
      exact sub
  case blockR p ih | blockL p ih =>
    rename_i s allowed _ bodies side _
    have pos := i.split_index (bodies.map (Formula.nabla s allowed)) side
    rw [Tree.shape, consume.eq_def]
    dsimp only
    generalize i.split (bodies.map (Formula.nabla s allowed)) side = choice at pos
    cases choice with
    | left j =>
      have lt : i.index < bodies.length := by
        rw [show i.index = j.index from pos.symm]
        simpa using j.index_lt
      rw [ite_eq_left lt]
      cases j.unmap (Formula.nabla s allowed) bodies with
      | found _ eq =>
        rw [<- eq] at step
        let .intro n (.intro t (.intro shape run)) := step.other (fun bad => by cases bad) (fun bad => by cases bad)
        subst v
        exact run _ (p.shape_active.trans free)
    | right j =>
      simp only [Focus.Split.locate, List.length_map] at pos
      rw [<- pos, ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]
      have sub := ih ((j.map (Formula.substitute (Logic.HigherOrder.Quantified.weakeningSubstitution s))).appendLeft bodies)
        (by rw [demand_substitute]; exact step) ok free
      erw [Focus.index_left, Focus.index_map] at sub
      exact sub
  all_goals rename_i p ih
  all_goals first
    | exact ih i step ok free
    | cases i with
      | head => exact step.left _ (p.shape_active.trans free) (fun bad => by cases bad) (fun bad => by cases bad)
      | tail j => first
        | exact ih j step ok free
        | exact ih (.tail (.tail j)) step ok free
        | exact ih (.tail j) step ok free

theorem route (test : Skeleton -> Skeleton -> Prop) (n : Nat) (t : Skeleton) (ft : t.active = false)
    {g c} (p : Tree .full h g c) {a rest} (i : Focus a g rest) (step : Handles test n t (demand a))
    (ok : p.check = true) (free : p.hasCut = false) :
    (consume (.rewrite n t) p.shape i.index).AllCuts test :=
  routeSelected test (.rewrite n t) ft p i (.cast step) ok free

theorem interaction {g d a c} (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    {n t} (shape : p.shape = .rewrite n t) (ready : Not (Deferred t))
    (fp : p.hasCut = false) (aq : q.check = true) (fq : q.hasCut = false) :
    (p.shape.interact q.shape).AllCuts (Smaller p.shape) := by
  have drops : Drops (demand a) n t := by
    cases p with
    | rewrite e u =>
      simp only [Tree.shape] at shape
      injection shape with en et
      subst n t
      rw [<- e.demand_eq]
      exact exposeDrops u fp ready _
    | _ => cases shape
  rw [shape]
  apply route _ n t (by rw [<- Tree.shape_active, shape] at fp; exact fp) q .head _ aq fq
  intro r fr
  exact .intro (.intro drops.1 (.intro fr drops.2))
    (.intro (allCuts_of_inactive drops.1 _) (allCuts_of_inactive fr _))

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteDescent
