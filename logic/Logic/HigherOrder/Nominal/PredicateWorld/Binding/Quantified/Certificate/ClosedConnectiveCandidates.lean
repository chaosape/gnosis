import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ClosedGenericCandidates

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Interpretation

open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates

/-- The closed interpretation of the unit is the checked unit candidate. -/
theorem closedCandidate_one {G} (h : History S N [] G) :
    closedCandidate h (.fixed .one) = Candidates.one := by
  have cast : closedAssignment_apply h (.fixed .one) =
      (rfl : (.fixed .one : Formula S N [] G) = .fixed .one) :=
    Subsingleton.elim _ _
  unfold closedCandidate
  rw [cast]
  change Saturated.retype rfl
    (Candidates.one (h := h)) = Candidates.one
  rfl

/-- The closed interpretation distributes through tensor. -/
theorem closedCandidate_tensor {G} (h : History S N [] G)
    (a b : Formula S N [] G) :
    closedCandidate h (.tensor a b) =
      Candidates.tensor (closedCandidate h a) (closedCandidate h b) := by
  unfold closedCandidate
  change Saturated.retype
    (pairCongr Formula.tensor
      (closedAssignment_apply h a) (closedAssignment_apply h b))
    (Candidates.tensor (interpretation a (closedAssignment h))
      (interpretation b (closedAssignment h))) = _
  rw [Saturated.retype_tensor]

/-- The closed interpretation distributes through linear implication. -/
theorem closedCandidate_lolli {G} (h : History S N [] G)
    (a b : Formula S N [] G) :
    closedCandidate h (.lolli a b) =
      Candidates.implication (closedCandidate h a) (closedCandidate h b) := by
  unfold closedCandidate
  change Saturated.retype
    (pairCongr Formula.lolli
      (closedAssignment_apply h a) (closedAssignment_apply h b))
    (Candidates.implication (interpretation a (closedAssignment h))
      (interpretation b (closedAssignment h))) = _
  rw [Saturated.retype_lolli]

/-- The closed interpretation distributes through additive conjunction. -/
theorem closedCandidate_conj {G} (h : History S N [] G)
    (a b : Formula S N [] G) :
    closedCandidate h (.conj a b) =
      Candidates.conjunction (closedCandidate h a) (closedCandidate h b) := by
  unfold closedCandidate
  change Saturated.retype
    (pairCongr Formula.conj
      (closedAssignment_apply h a) (closedAssignment_apply h b))
    (Candidates.conjunction (interpretation a (closedAssignment h))
      (interpretation b (closedAssignment h))) = _
  rw [Saturated.retype_conj]

/-- The closed interpretation distributes through additive disjunction. -/
theorem closedCandidate_plus {G} (h : History S N [] G)
    (a b : Formula S N [] G) :
    closedCandidate h (.plus a b) =
      Candidates.disjunction (closedCandidate h a) (closedCandidate h b) := by
  unfold closedCandidate
  change Saturated.retype
    (pairCongr Formula.plus
      (closedAssignment_apply h a) (closedAssignment_apply h b))
    (Candidates.disjunction (interpretation a (closedAssignment h))
      (interpretation b (closedAssignment h))) = _
  rw [Saturated.retype_plus]

/-- The closed interpretation distributes through the exponential. -/
theorem closedCandidate_bang {G} (h : History S N [] G)
    (a : Formula S N [] G) :
    closedCandidate h (.bang a) =
      Candidates.exponential (closedCandidate h a) := by
  unfold closedCandidate
  change Saturated.retype
    (congrArg Formula.bang (closedAssignment_apply h a))
    (Candidates.exponential (interpretation a (closedAssignment h))) = _
  rw [Saturated.retype_bang]

theorem closed_oneIntro {G} (h : History S N [] G) :
    (closedCandidate h (.fixed .one)).predicate
      (.oneR : Tree .full h [] (.fixed .one)) := by
  rw [closedCandidate_one h]
  exact Candidates.oneIntro

theorem closed_oneTest {G d c} (h : History S N [] G)
    (q : Tree .full h d c) (checkedRun : Candidates.CheckedTerminating q) :
    Candidates.Tests (closedCandidate h (.fixed .one)).predicate (.oneL q) := by
  rw [closedCandidate_one h]
  exact Candidates.oneTest q checkedRun

theorem closed_tensorIntro {G g d} (h : History S N [] G)
    {a b : Formula S N [] G}
    (p : Tree .full h g a) (q : Tree .full h d b)
    (left : (closedCandidate h a).predicate p)
    (right : (closedCandidate h b).predicate q) :
    (closedCandidate h (.tensor a b)).predicate (.tensorR p q) := by
  rw [closedCandidate_tensor h a b]
  exact Candidates.tensorIntro (closedCandidate h a) (closedCandidate h b)
    p q left right

theorem closed_tensorTest {G e} (h : History S N [] G)
    {a b c : Formula S N [] G}
    (r : Tree .full h (a :: b :: e) c)
    (test : Candidates.TensorTest (closedCandidate h a) (closedCandidate h b) r) :
    Candidates.Tests (closedCandidate h (.tensor a b)).predicate (.tensorL r) := by
  rw [closedCandidate_tensor h a b]
  exact Candidates.tensorTest (closedCandidate h a) (closedCandidate h b) r test

theorem closed_implicationIntro {G g} (h : History S N [] G)
    {a b : Formula S N [] G}
    (body : Tree .full h (a :: g) b)
    (realizes : Candidates.FunctionBody
      (closedCandidate h a) (closedCandidate h b) body) :
    (closedCandidate h (.lolli a b)).predicate (.lolliR body) := by
  rw [closedCandidate_lolli h a b]
  exact Candidates.implicationIntro
    (closedCandidate h a) (closedCandidate h b) body realizes

theorem closed_implicationTest {G d e} (h : History S N [] G)
    {a b c : Formula S N [] G}
    (q : Tree .full h d a) (r : Tree .full h (b :: e) c)
    (argument : (closedCandidate h a).predicate q)
    (continuation : Candidates.Tests (closedCandidate h b).predicate r) :
    Candidates.Tests (closedCandidate h (.lolli a b)).predicate (.lolliL q r) := by
  rw [closedCandidate_lolli h a b]
  exact Candidates.implicationTest
    (closedCandidate h a) (closedCandidate h b) q r argument continuation

theorem closed_conjunctionIntro {G g} (h : History S N [] G)
    {a b : Formula S N [] G}
    (p : Tree .full h g a) (q : Tree .full h g b)
    (left : (closedCandidate h a).predicate p)
    (right : (closedCandidate h b).predicate q) :
    (closedCandidate h (.conj a b)).predicate (.withR p q) := by
  rw [closedCandidate_conj h a b]
  exact Candidates.conjunctionIntro
    (closedCandidate h a) (closedCandidate h b) p q left right

theorem closed_conjunctionLeftTest {G d} (h : History S N [] G)
    {a b c : Formula S N [] G}
    (q : Tree .full h (a :: d) c)
    (test : Candidates.Tests (closedCandidate h a).predicate q) :
    Candidates.Tests (closedCandidate h (.conj a b)).predicate (.withL1 q) := by
  rw [closedCandidate_conj h a b]
  exact Candidates.conjunctionLeftTest
    (closedCandidate h a) (closedCandidate h b) q test

theorem closed_conjunctionRightTest {G d} (h : History S N [] G)
    {a b c : Formula S N [] G}
    (q : Tree .full h (b :: d) c)
    (test : Candidates.Tests (closedCandidate h b).predicate q) :
    Candidates.Tests (closedCandidate h (.conj a b)).predicate (.withL2 q) := by
  rw [closedCandidate_conj h a b]
  exact Candidates.conjunctionRightTest
    (closedCandidate h a) (closedCandidate h b) q test

theorem closed_disjunctionLeftIntro {G g} (h : History S N [] G)
    {a b : Formula S N [] G}
    (p : Tree .full h g a) (member : (closedCandidate h a).predicate p) :
    (closedCandidate h (.plus a b)).predicate (.plusR1 p) := by
  rw [closedCandidate_plus h a b]
  exact Candidates.disjunctionLeftIntro
    (closedCandidate h a) (closedCandidate h b) p member

theorem closed_disjunctionRightIntro {G g} (h : History S N [] G)
    {a b : Formula S N [] G}
    (p : Tree .full h g b) (member : (closedCandidate h b).predicate p) :
    (closedCandidate h (.plus a b)).predicate (.plusR2 p) := by
  rw [closedCandidate_plus h a b]
  exact Candidates.disjunctionRightIntro
    (closedCandidate h a) (closedCandidate h b) p member

theorem closed_disjunctionTest {G d} (h : History S N [] G)
    {a b c : Formula S N [] G}
    (q : Tree .full h (a :: d) c) (r : Tree .full h (b :: d) c)
    (left : Candidates.Tests (closedCandidate h a).predicate q)
    (right : Candidates.Tests (closedCandidate h b).predicate r) :
    Candidates.Tests (closedCandidate h (.plus a b)).predicate (.plusL q r) := by
  rw [closedCandidate_plus h a b]
  exact Candidates.disjunctionTest
    (closedCandidate h a) (closedCandidate h b) q r left right

theorem closed_exponentialIntro {G g} (h : History S N [] G)
    {a : Formula S N [] G}
    (p : Tree .full h g a) (legal : reusable g = true)
    (member : (closedCandidate h a).predicate p) :
    (closedCandidate h (.bang a)).predicate (.promote p) := by
  rw [closedCandidate_bang h a]
  exact Candidates.exponentialIntro (closedCandidate h a) p legal member

theorem closed_exponentialDerelictTest {G d} (h : History S N [] G)
    {a c : Formula S N [] G}
    (q : Tree .full h (a :: d) c)
    (test : Candidates.Tests (closedCandidate h a).predicate q) :
    Candidates.Tests (closedCandidate h (.bang a)).predicate (.derelict q) := by
  rw [closedCandidate_bang h a]
  exact Candidates.exponentialDerelictTest (closedCandidate h a) q test

theorem closed_exponentialWeakenTest {G d} (h : History S N [] G)
    {a c : Formula S N [] G}
    (q : Tree .full h d c) (checkedRun : Candidates.CheckedTerminating q) :
    Candidates.Tests (closedCandidate h (.bang a)).predicate (.weaken q) := by
  rw [closedCandidate_bang h a]
  exact Candidates.exponentialWeakenTest (closedCandidate h a) q checkedRun

theorem closed_exponentialContractTest {G d} (h : History S N [] G)
    {a c : Formula S N [] G}
    (q : Tree .full h (.bang a :: .bang a :: d) c)
    (test : Candidates.TwoUseTest (closedCandidate h (.bang a)) q) :
    Candidates.Tests (closedCandidate h (.bang a)).predicate (.contract q) := by
  rw [closedCandidate_bang h a] at test
  rw [closedCandidate_bang h a]
  exact Candidates.exponentialContractTest (closedCandidate h a) q test

end Interpretation
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
