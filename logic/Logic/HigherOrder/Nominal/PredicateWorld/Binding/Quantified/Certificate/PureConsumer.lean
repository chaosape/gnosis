import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FactSplice
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ReductionResult
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Reusable

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

theorem factInjective {P G} {a b : Equational.Fact S N G}
    (eq : Formula.fact (P := P) a = Formula.fact b) : a = b := by
  cases a <;> cases b <;> cases eq <;> rfl

theorem factContextReusable {P G} (fs : List (Equational.Fact S N G)) :
    reusable (P := P) (fs.map Formula.fact) = true := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases f <;> exact ih

/-- An adapter for the existing rules with a pure fact prefix. This is not a
    new object rule: build emits facts, contradiction, rewriting or factL. -/
inductive PureConsumer {P G} (h : History S N P G) (fs : List (Equational.Fact S N G)) :
    Context S N P G -> Formula S N P G -> Type where
  | facts {f} : FactTree h.terms fs f -> PureConsumer h fs [] (.fact f)
  | absurd {d c} : ConflictTree h.terms fs -> PureConsumer h fs d c
  | rewrite {d a b} : InstanceTree h fs a b -> Tree .full h d a -> PureConsumer h fs d b
  | drop {d c} : Tree .full h d c -> PureConsumer h fs d c

def PureConsumer.check {P G h fs d c} : PureConsumer (S := S) (N := N) (P := P) (G := G) h fs d c -> Bool
  | .facts e => e.check
  | .absurd e => e.check
  | .rewrite e p => e.check && p.check
  | .drop p => p.check

def PureConsumer.build {P G h fs d c} (q : PureConsumer (S := S) (N := N) (P := P) (G := G) h fs d c) :
    ReductionResult h (fs.map Formula.fact ++ d) c q.check := by
  match q with
  | .facts e =>
    have result : ReductionResult h (fs.map Formula.fact) _ e.check := .mk (.facts e) (fun ok => ok)
    exact result.castContext (List.append_nil _).symm
  | .absurd e => exact .mk (.absurdFacts e) (fun ok => ok)
  | .rewrite e p => exact .mk (.rewrite e p) (fun ok => ok)
  | .drop p =>
    let result := Tree.weakenReusable (fs.map Formula.fact) (factContextReusable fs) p
    exact .mk result.tree result.acceptance

def PureConsumer.splice {P G h fs d c pre rest f}
    (q : PureConsumer (S := S) (N := N) (P := P) (G := G) h fs d c)
    (evidence : FactTree h.terms pre f) (focus : Focus f fs rest) :
    {out : PureConsumer h (pre ++ rest) d c // evidence.check = true -> q.check = true -> out.check = true} := by
  match q with
  | .facts q =>
    let r := evidence.splice focus q
    exact .mk (.facts r.val) r.property
  | .absurd q =>
    let r := ConflictTree.splice evidence focus q
    exact .mk (.absurd r.val) r.property
  | .rewrite eq p =>
    let r := InstanceTree.splice evidence focus eq
    exact .mk (.rewrite r.val p) (by
      intro hp hq
      simp only [check, Bool.and_eq_true] at hq |-
      exact .intro (r.property hp hq.1) hq.2)
  | .drop p => exact .mk (.drop p) (fun _ ok => ok)

theorem PureConsumer.buildAccepted {P G h fs d c}
    (q : PureConsumer (S := S) (N := N) (P := P) (G := G) h fs d c) (ok : q.check = true) :
    q.build.tree.check = true := q.build.acceptance ok

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
