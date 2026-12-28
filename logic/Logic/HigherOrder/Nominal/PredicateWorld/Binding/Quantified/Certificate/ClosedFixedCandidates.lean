import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FixedCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InterpretationSubstitution

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Interpretation

open Logic.HigherOrder.Quantified (identitySubstitution)

/-- The identity assignment for formulas with no predicate parameters. This
    is a concrete assignment, not a new class of candidate parameters. -/
def closedAssignment {G} (h : History S N [] G) : Assignment h [] G where
  terms := identitySubstitution G
  values := fun i => nomatch i

private theorem lift_empty {K G} (r : Logic.HigherOrder.Nominal.PredicateWorld.Binding.Replacement S N [] [] G) :
    @Logic.HigherOrder.Nominal.PredicateWorld.Binding.Replacement.lift
        S N [] [] G K r =
      @Logic.HigherOrder.Nominal.PredicateWorld.Binding.Replacement.identity
        S N [K] G := by
  funext J i
  cases i with
  | here => rfl
  | there j => cases j

private theorem replace_empty {G}
    (r : Logic.HigherOrder.Nominal.PredicateWorld.Binding.Replacement S N [] [] G) :
    (a : Formula S N [] G) -> a.replace r = a
  | .fixed _ => rfl
  | .pred position _ => nomatch position
  | .tensor a b => by
      simp only [Formula.replace, replace_empty r a, replace_empty r b]
  | .lolli a b => by
      simp only [Formula.replace, replace_empty r a, replace_empty r b]
  | .conj a b => by
      simp only [Formula.replace, replace_empty r a, replace_empty r b]
  | .plus a b => by
      simp only [Formula.replace, replace_empty r a, replace_empty r b]
  | .bang a => by simp only [Formula.replace, replace_empty r a]
  | .all s a => by
      simp only [Formula.replace]
      rw [replace_empty (r.mapTerms (Logic.HigherOrder.Quantified.weakeningSubstitution s)) a]
  | .ex s a => by
      simp only [Formula.replace]
      rw [replace_empty (r.mapTerms (Logic.HigherOrder.Quantified.weakeningSubstitution s)) a]
  | .nabla s allowed a => by
      simp only [Formula.replace]
      rw [replace_empty (r.mapTerms (Logic.HigherOrder.Quantified.weakeningSubstitution s)) a]
  | .allPred K a => by
      simp only [Formula.replace]
      rw [lift_empty (K := K) r, Formula.replaceIdentity]
  | .exPred K a => by
      simp only [Formula.replace]
      rw [lift_empty (K := K) r, Formula.replaceIdentity]

theorem closedAssignment_apply {G} (h : History S N [] G)
    (a : Formula S N [] G) : (closedAssignment h).apply a = a := by
  unfold Assignment.apply Assignment.predicates closedAssignment
  rw [Formula.substituteIdentity]
  exact replace_empty _ a

private theorem cutFree_retype_eq {G} (h : History S N [] G) {a b : Formula S N [] G}
    (eq : a = b) :
    Candidates.cutFreeCandidate h a =
      Saturated.retype eq.symm (Candidates.cutFreeCandidate h b) := by
  cases eq
  rfl

private theorem Tree.retype_symm_retype {m P G} {h : History S N P G}
    {g : Context S N P G} {a b : Formula S N P G} (eq : a = b)
    (p : Tree m h g a) : (p.retype rfl eq).retype rfl eq.symm = p := by
  cases eq
  rfl

/-- The closed formula interpretation of equality reduces to the checked
    semantic pure-fact candidate at the raw equality formula. -/
theorem closed_equal_candidate {G} (h : History S N [] G) {s}
    (t u : Term S G s) :
    interpretation (.fixed (.equal t u)) (closedAssignment h) =
      Saturated.retype (closedAssignment_apply h (.fixed (.equal t u))).symm
        (Candidates.factCandidate (h := h) (f := .equal t u)) := by
  rw [interpretation_fixed]
  let fLeft : Equational.Fact S N G :=
    .equal (subst (closedAssignment h).terms t) (subst (closedAssignment h).terms u)
  change Candidates.factCandidate (h := h) (f := fLeft) =
    Saturated.retype (closedAssignment_apply h (.fixed (.equal t u))).symm
      (Candidates.factCandidate (h := h) (f := .equal t u))
  have factEq : Formula.fact (P := []) fLeft = Formula.fact (P := []) (.equal t u) := by
    simp only [fLeft, Formula.fact, closedAssignment, identitySubstitution, substIdentity]
  have castEq : closedAssignment_apply h (.fixed (.equal t u)) = factEq :=
    Subsingleton.elim _ _
  rw [castEq]
  exact (Saturated.retype_factCandidate factEq.symm).symm

theorem closed_fresh_candidate {G} (h : History S N [] G) {s t}
    (allowed : List.Mem s N) (name : Term S G s) (value : Term S G t) :
    interpretation (.fixed (.fresh s allowed name value)) (closedAssignment h) =
      Saturated.retype
        (closedAssignment_apply h (.fixed (.fresh s allowed name value))).symm
        (Candidates.factCandidate (h := h) (f := .fresh allowed name value)) := by
  rw [interpretation_fixed]
  let fLeft : Equational.Fact S N G :=
    .fresh allowed (subst (closedAssignment h).terms name)
      (subst (closedAssignment h).terms value)
  change Candidates.factCandidate (h := h) (f := fLeft) =
    Saturated.retype
      (closedAssignment_apply h (.fixed (.fresh s allowed name value))).symm
      (Candidates.factCandidate (h := h) (f := .fresh allowed name value))
  have factEq : Formula.fact (P := []) fLeft =
      Formula.fact (P := []) (.fresh allowed name value) := by
    simp only [fLeft, Formula.fact, closedAssignment, identitySubstitution, substIdentity]
  have castEq : closedAssignment_apply h (.fixed (.fresh s allowed name value)) = factEq :=
    Subsingleton.elim _ _
  rw [castEq]
  exact (Saturated.retype_factCandidate factEq.symm).symm

theorem closed_fact_candidate {G} (h : History S N [] G)
    (f : Equational.Fact S N G) :
    interpretation (Formula.fact f) (closedAssignment h) =
      Saturated.retype (closedAssignment_apply h (Formula.fact f)).symm
        (Candidates.factCandidate (h := h) (f := f)) := by
  cases f with
  | equal t u => exact closed_equal_candidate h t u
  | fresh allowed name value =>
      exact closed_fresh_candidate h allowed name value

/-- Any checked pure evidence for a closed equality or freshness fact belongs
    to its actual formula interpretation. -/
theorem closed_factEvidenceMember {G} (h : History S N [] G)
    (f : Equational.Fact S N G) (evidence : FactTree h.terms [] f)
    (accepted : evidence.check = true) :
    (interpretation (Formula.fact f) (closedAssignment h)).predicate
      ((Tree.facts (m := .full) evidence).retype rfl
        (closedAssignment_apply h (Formula.fact f)).symm) := by
  let cast := (closedAssignment_apply h (Formula.fact f)).symm
  let p := (Tree.facts (m := .full) evidence).retype (P := []) rfl cast
  have raw : (Candidates.factCandidate (h := h) (f := f)).predicate
      (Tree.facts (m := .full) evidence) :=
    Candidates.factCandidateEvidenceMember f evidence accepted
  rw [closed_fact_candidate]
  refine (Saturated.retypeMember cast
    (Candidates.factCandidate (h := h) (f := f)) p).mpr ?_
  have back : p.retype rfl cast.symm = Tree.facts (m := .full) evidence := by
    simpa [p] using Tree.retype_symm_retype cast (Tree.facts (m := .full) evidence)
  rw [back]
  exact raw

/-- A resource-carrying equality or freshness fact belongs to the actual
    closed formula interpretation when its unit resource belongs to `one`. -/
theorem closed_factResourceMember {G} (h : History S N [] G)
    (f : Equational.Fact S N G) (evidence : FactTree h.terms [] f)
    (g : Context S N [] G) (resource : Tree .full h g (.fixed .one))
    (evidenceAccepted : evidence.check = true)
    (resourceMember : Candidates.one.predicate resource) :
    (interpretation (Formula.fact f) (closedAssignment h)).predicate
      ((Tree.factR evidence resource).retype rfl
        (closedAssignment_apply h (Formula.fact f)).symm) := by
  let cast := (closedAssignment_apply h (Formula.fact f)).symm
  let p := (Tree.factR evidence resource).retype (P := []) rfl cast
  have raw : (Candidates.factCandidate (h := h) (f := f)).predicate
      (Tree.factR evidence resource) :=
    Candidates.factCandidateResourceMember f evidence resource evidenceAccepted resourceMember
  rw [closed_fact_candidate]
  refine (Saturated.retypeMember cast
    (Candidates.factCandidate (h := h) (f := f)) p).mpr ?_
  have back : p.retype rfl cast.symm = Tree.factR evidence resource := by
    simpa [p] using Tree.retype_symm_retype cast (Tree.factR evidence resource)
  rw [back]
  exact raw

/-- Equality evidence belongs to the actual closed formula interpretation. -/
theorem closed_equalEvidenceMember {G} (h : History S N [] G) {s}
    (t u : Term S G s) (evidence : FactTree h.terms [] (.equal t u))
    (accepted : evidence.check = true) :
    (interpretation (.fixed (.equal t u)) (closedAssignment h)).predicate
      ((Tree.facts evidence).retype rfl
        (closedAssignment_apply h (.fixed (.equal t u))).symm) := by
  exact closed_factEvidenceMember h (.equal t u) evidence accepted

/-- Freshness evidence belongs to the actual closed formula interpretation. -/
theorem closed_freshEvidenceMember {G} (h : History S N [] G) {s t}
    (allowed : List.Mem s N) (name : Term S G s) (value : Term S G t)
    (evidence : FactTree h.terms [] (.fresh allowed name value))
    (accepted : evidence.check = true) :
    (interpretation (.fixed (.fresh s allowed name value))
      (closedAssignment h)).predicate
      ((Tree.facts evidence).retype rfl
        (closedAssignment_apply h
          (.fixed (.fresh s allowed name value))).symm) := by
  exact closed_factEvidenceMember h (.fresh allowed name value) evidence accepted

end Interpretation
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
