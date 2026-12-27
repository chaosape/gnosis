import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ReductionResult
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Principal
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RewriteCommuting

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Factor closed fact evidence from its linear resource proof before any
    consumer rule. The resource proof is consumed exactly once, outside
    promotion or any duplication of the closed pure evidence. -/
def Tree.factorFactResource {P G} {h : History S N P G} {g d f c}
    (evidence : FactTree h.terms [] f) (resource : Tree .full h g (.fixed .one))
    (consumer : Tree .full h (.fact f :: d) c) :
    ReductionResult h (g ++ d) c ((evidence.check && resource.check) && consumer.check) :=
  .mk (.cut resource (.oneL (.cut (.facts evidence) consumer))) (by
    simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
    exact fun accepted => .intro accepted.1.2 (.intro accepted.1.1 accepted.2))

theorem Tree.factorFactResourceAccepted {P G} {h : History S N P G} {g d f c}
    (evidence : FactTree h.terms [] f) (resource : Tree .full h g (.fixed .one))
    (consumer : Tree .full h (.fact f :: d) c)
    (he : evidence.check = true) (hr : resource.check = true) (hc : consumer.check = true) :
    (Tree.factorFactResource evidence resource consumer).tree.check = true :=
  (Tree.factorFactResource evidence resource consumer).acceptance (by rw [he, hr, hc]; rfl)

/-- Keep the consumer index independent while inspecting a fact constructor. -/
def Tree.producerBase {P G} {h : History S N P G} {g d ds a c}
    (p : Tree .full h g a) (q : Tree .full h ds c) (front : ds = a :: d) :
    ReductionResult h (g ++ d) c (p.check && q.check) := by
  match p with
  | .factR evidence resource =>
    cases front
    exact Tree.factorFactResource evidence resource q
  | other =>
    cases front
    let result := (Tree.cut other q).reduceRoot
    exact .mk result.val (by
      intro accepted
      apply result.property
      simpa only [Tree.check, fullMode, Bool.true_and] using accepted)

/-- Move a cut above a producer's left rule. Right introductions use the
    principal reducer. Newly constructed cuts wait for another sweep. -/
def Tree.producerCut {P G} {h : History S N P G} {g d a c}
    (p : Tree .full h g a) (q : Tree .full h (a :: d) c) :
    ReductionResult h (g ++ d) c (p.check && q.check) := by
  match p with
  | .exchange perm p =>
    exact .mk (.exchange (perm.appendRight d) (.cut p q)) (by
      simp only [Tree.check, fullMode, Bool.true_and]
      exact fun ok => ok)
  | .oneL p =>
    exact .mk (.oneL (.cut p q)) (by
      simp only [Tree.check, fullMode, Bool.true_and]
      exact fun ok => ok)
  | .tensorL p =>
    exact .mk (.tensorL (.cut p q)) (by
      simp only [Tree.check, fullMode, Bool.true_and]
      exact fun ok => ok)
  | .withL1 p =>
    exact .mk (.withL1 (.cut p q)) (by
      simp only [Tree.check, fullMode, Bool.true_and]
      exact fun ok => ok)
  | .withL2 p =>
    exact .mk (.withL2 (.cut p q)) (by
      simp only [Tree.check, fullMode, Bool.true_and]
      exact fun ok => ok)
  | .derelict p =>
    exact .mk (.derelict (.cut p q)) (by
      simp only [Tree.check, fullMode, Bool.true_and]
      exact fun ok => ok)
  | .weaken p =>
    exact .mk (.weaken (.cut p q)) (by
      simp only [Tree.check, fullMode, Bool.true_and]
      exact fun ok => ok)
  | .contract p =>
    exact .mk (.contract (.cut p q)) (by
      simp only [Tree.check, fullMode, Bool.true_and]
      exact fun ok => ok)
  | .allL value p =>
    exact .mk (.allL value (.cut p q)) (by
      simp only [Tree.check, fullMode, Bool.true_and]
      exact fun ok => ok)
  | .allPredL value p =>
    exact .mk (.allPredL value (.cut p q)) (by
      simp only [Tree.check, fullMode, Bool.true_and]
      exact fun ok => ok)
  | .factL fact p =>
    exact .mk (.factL fact (.cut p q)) (by
      simp only [Tree.check, fullMode, Bool.true_and]
      exact fun ok => ok)
  | .contractFact fact p =>
    exact .mk (.contractFact fact (.cut p q)) (by
      simp only [Tree.check, fullMode, Bool.true_and]
      exact fun ok => ok)
  | .plusL p r =>
    exact .mk (.plusL (.cut p q) (.cut r q)) (by
      simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
      exact fun ok => .intro (.intro ok.1.1 ok.2) (.intro ok.1.2 ok.2))
  | .lolliL (Gamma := left) (Delta := right) (A := aa) (B := bb) p r =>
    have result : ReductionResult _ _ _ (((p.check && r.check) && q.check)) :=
      .mk (.lolliL p (.cut r q)) (by
        simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
        exact fun ok => .intro ok.1.1 (.intro ok.1.2 ok.2))
    simp only [Tree.check]
    exact result.castContext (List.append_assoc (Formula.lolli aa bb :: left) right d).symm
  | .exL (s := s) (g := side) (a := body) p =>
    let lifted := q.enterOrdinary s
    have child : ReductionResult (.ordinary s h)
        ((body :: weakenTerm s side) ++ weakenTerm s d) _ (p.check && q.check) :=
      .mk (.cut p lifted.tree) (by
        simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
        exact fun ok => .intro ok.1 (lifted.acceptance ok.2))
    let adjusted := child.castContext (show
        (body :: weakenTerm s side) ++ weakenTerm s d = body :: weakenTerm s (side ++ d) from by
      simp only [weakenTerm, List.map_append, List.cons_append])
    exact .mk (.exL adjusted.tree) adjusted.acceptance
  | .exPredL (K := K) (g := side) (a := body) p =>
    let lifted := q.enterPredicate K
    have child : ReductionResult (.predicate K h)
        ((body :: weakenPredicate K side) ++ weakenPredicate K d) _ (p.check && q.check) :=
      .mk (.cut p lifted.tree) (by
        simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
        exact fun ok => .intro ok.1 (lifted.acceptance ok.2))
    let adjusted := child.castContext (show
        (body :: weakenPredicate K side) ++ weakenPredicate K d = body :: weakenPredicate K (side ++ d) from by
      simp only [weakenPredicate, List.map_append, List.cons_append])
    exact .mk (.exPredL adjusted.tree) adjusted.acceptance
  | .blockL (s := s) (allowed := allowed) (bodies := bodies) (g := side) p =>
    let lifted := q.enterFresh s allowed
    have child : ReductionResult (.fresh s allowed h)
        ((bodies ++ weakenTerm s side) ++ weakenTerm s d) _ (p.check && q.check) :=
      .mk (.cut p lifted.tree) (by
        simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
        exact fun ok => .intro ok.1 (lifted.acceptance ok.2))
    let adjusted := child.castContext (show
        (bodies ++ weakenTerm s side) ++ weakenTerm s d = bodies ++ weakenTerm s (side ++ d) from by
      simp only [weakenTerm, List.map_append, List.append_assoc])
    have result : ReductionResult h (bodies.map (.nabla s allowed) ++ (side ++ d)) c
        (p.check && q.check) := .mk (.blockL adjusted.tree) adjusted.acceptance
    exact result.castContext (List.append_assoc _ side d).symm
  | .rewrite evidence p =>
    let exposed := p.rewriteStep evidence
    exact .mk (.cut exposed.tree q) (by
      intro accepted
      have checked := Bool.and_eq_true_iff.mp accepted
      simp only [Tree.check, fullMode, Bool.true_and, Bool.and_eq_true]
      exact .intro (exposed.acceptance checked.1) checked.2)
  | .zeroL => exact .mk .zeroL (fun _ => rfl)
  | .absurdFacts (fs := fs) (g := rest) fact =>
    have result : ReductionResult h (fs.map Formula.fact ++ (rest ++ d)) c
        (fact.check && q.check) := .mk (.absurdFacts fact) (by
      simp only [Tree.check, Bool.and_eq_true]
      exact fun ok => ok.1)
    exact result.castContext (List.append_assoc _ rest d).symm
  | other => exact other.producerBase q rfl

theorem Tree.producerCutAccepted {P G} {h : History S N P G} {g d a c}
    (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (hp : p.check = true) (hq : q.check = true) :
    (p.producerCut q).tree.check = true :=
  (p.producerCut q).acceptance (by simp only [hp, hq, Bool.and_self])

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
