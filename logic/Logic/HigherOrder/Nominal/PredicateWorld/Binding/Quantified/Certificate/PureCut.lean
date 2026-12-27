import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.PureConsumer
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Producer

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Compose pure evidence without dropping the producer's linear resources.
    A factR producer's proof of one remains as an explicit unit cut. -/
def Tree.pureCut {P G} {h : History S N P G} {g d a c fs rest f}
    (p : Tree .full h g a) (q : PureConsumer h fs d c)
    (focus : Focus f fs rest) (isFact : a = Formula.fact f) :
    ReductionResult h (g ++ (rest.map Formula.fact ++ d)) c (p.check && q.check) := by
  match p with
  | .facts (fs := pre) evidence =>
    have same := factInjective isFact
    cases same
    let replaced := q.splice evidence focus
    let built := replaced.val.build
    have result : ReductionResult h ((pre ++ rest).map Formula.fact ++ d) c
        (evidence.check && q.check) := .mk built.tree (by
      intro ok
      apply built.acceptance
      exact replaced.property (Bool.and_eq_true_iff.mp ok).1 (Bool.and_eq_true_iff.mp ok).2)
    exact result.castContext (by rw [List.map_append, List.append_assoc])
  | .factR evidence resource =>
    have same := factInjective isFact
    cases same
    let replaced := q.splice evidence focus
    let built := replaced.val.build
    exact .mk (.cut resource (.oneL built.tree)) (by
      simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
      exact fun ok => .intro ok.1.2 (built.acceptance (replaced.property ok.1.1 ok.2)))
  | other =>
    cases isFact
    let built := q.build
    let selected := (focus.map Formula.fact).appendRight d
    let result := other.producerCut (.exchange selected.front built.tree)
    exact .mk result.tree (by
      intro ok
      apply result.acceptance
      exact Bool.and_eq_true_iff.mpr (.intro (Bool.and_eq_true_iff.mp ok).1
        (built.acceptance (Bool.and_eq_true_iff.mp ok).2)))

/-- Pure assumptions may be reused, but the resource proof in factR is
    consumed once. Only the closed evidence is copied in that case. -/
def Tree.pureContractCut {P G} {h : History S N P G} {g d a c f}
    (p : Tree .full h g a) (q : Tree .full h (.fact f :: .fact f :: d) c)
    (isFact : a = Formula.fact f) :
    ReductionResult h (g ++ d) c (p.check && q.check) := by
  match p with
  | .facts (fs := pre) evidence =>
    have same := factInjective isFact
    cases same
    let producer := Tree.facts (m := .full) (h := h) evidence
    let first := Tree.cut producer q
    let second := Tree.cut producer (.exchange (Permutation.pullFront _ (pre.map Formula.fact) d) first)
    let result := Tree.contractReusable (pre.map Formula.fact) (factContextReusable pre) second
    exact .mk result.tree (by
      intro ok
      apply result.acceptance
      simp only [producer, first, second, Tree.check, fullMode, Bool.true_and, Bool.and_eq_true] at ok |-
      exact .intro ok.1 (.intro ok.1 ok.2))
  | .factR evidence resource =>
    have same := factInjective isFact
    cases same
    let closed := Tree.facts (m := .full) (h := h) (fs := []) evidence
    let first := Tree.cut closed q
    let second := Tree.cut closed first
    exact .mk (.cut resource (.oneL second)) (by
      simp only [closed, first, second, Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
      exact fun ok => .intro ok.1.2 (.intro ok.1.1 (.intro ok.1.1 ok.2)))
  | other =>
    cases isFact
    exact other.producerCut (.contractFact f q)

theorem Tree.pureContractCutAccepted {P G} {h : History S N P G} {g d a c f}
    (p : Tree .full h g a) (q : Tree .full h (.fact f :: .fact f :: d) c)
    (isFact : a = Formula.fact f) (hp : p.check = true) (hq : q.check = true) :
    (p.pureContractCut q isFact).tree.check = true :=
  (p.pureContractCut q isFact).acceptance (by rw [hp, hq]; rfl)

def Tree.pureStructuralCut {P G} {h : History S N P G} {g d ds a c}
    (p : Tree .full h g a) (q : Tree .full h ds c) (front : ds = a :: d) :
    ReductionResult h (g ++ d) c (p.check && q.check) := by
  match q with
  | .id =>
    -- Identity remains a principal identity cut after consumer commuting.
    -- In particular, it does not demand expansion of a producer rewrite.
    have heads := List.cons.inj front
    cases heads.1
    cases heads.2
    have result : ReductionResult h g _ (p.check && true) :=
      .mk p (by intro accepted; simpa only [Bool.and_true] using accepted)
    exact result.castContext (List.append_nil g).symm
  | .factL fact q =>
    have heads := List.cons.inj front
    cases heads.2
    exact p.pureCut (fs := [fact]) (.drop q) .head heads.1.symm
  | .contractFact fact q =>
    have heads := List.cons.inj front
    cases heads.2
    have same := heads.1
    cases same
    exact p.pureContractCut q rfl
  | other =>
    cases front
    exact p.producerCut other

theorem Tree.pureCutAccepted {P G} {h : History S N P G} {g d a c fs rest f}
    (p : Tree .full h g a) (q : PureConsumer h fs d c)
    (focus : Focus f fs rest) (isFact : a = Formula.fact f)
    (hp : p.check = true) (hq : q.check = true) :
    (p.pureCut q focus isFact).tree.check = true :=
  (p.pureCut q focus isFact).acceptance (by rw [hp, hq]; rfl)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
