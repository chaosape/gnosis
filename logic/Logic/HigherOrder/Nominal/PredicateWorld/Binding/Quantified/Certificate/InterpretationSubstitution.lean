import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Interpretation

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Interpretation

open Logic.HigherOrder.Quantified (composeSubstitution liftSubstitution)
open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates

variable {S : Signature} {N : List (Ty S.arity)}

universe u

theorem pairCongr {A B C : Type u} (f : A -> B -> C) {a a' : A} {b b' : B}
    (one : a = a') (two : b = b') : f a b = f a' b' := by
  rw [one, two]

namespace Assignment

variable {P G D Q H R J} {k : History S N Q H} {l : History S N R J}

theorem restrictTermsTransport (sigma : Substitution S G D)
    (e : Assignment k P D) (m : WorldMap k l) :
    (e.transport m).restrictTerms sigma = (e.restrictTerms sigma).transport m := by
  apply ext
  . intro A v
    change composeSubstitution sigma (composeSubstitution e.terms m.terms) v =
      composeSubstitution (composeSubstitution sigma e.terms) m.terms v
    exact congrArg (fun rho : Substitution S G J => rho (A := A) v)
      (Logic.HigherOrder.Nominal.Inductive.Positive.argsComposition
        sigma e.terms m.terms).symm
  . intro K i
    rfl

theorem restrictTermsEigenTerm {s} (sigma : Substitution S G D)
    (e : Assignment k P D) :
    (e.eigenTerm s).restrictTerms (liftSubstitution s sigma) =
      (e.restrictTerms sigma).eigenTerm s := by
  unfold eigenTerm
  rw [restrictTermsTerm]
  exact congrArg (Assignment.term (.var .here))
    (restrictTermsTransport sigma e (WorldMap.dropOrdinary k s))

theorem restrictTermsFormal (K : List (Ty S.arity))
    (sigma : Substitution S G D) (e : Assignment k P D) :
    (e.formal K).restrictTerms sigma = (e.restrictTerms sigma).formal K := by
  unfold formal
  apply ext
  . intro A v
    rfl
  . intro J i
    cases i <;> rfl

end Assignment

theorem Saturated.retype_pushSame {P G Q H} {h : History S N P G} {k : History S N Q H}
    {a : Formula S N P G} (x : Saturated h a) (m n : WorldMap h k)
    (same : m.SameSubstitution n) {z : Formula S N Q H}
    (one : m.apply a = z) (two : n.apply a = z) :
    Saturated.retype one (x.push m) = Saturated.retype two (x.push n) := by
  calc
    Saturated.retype one (x.push m) =
        Saturated.retype (same.apply a |>.trans two) (x.push m) :=
      Saturated.retype_proofIrrel one (same.apply a |>.trans two) _
    _ = Saturated.retype two (Saturated.retype (same.apply a) (x.push m)) :=
      (Saturated.retype_trans (same.apply a) two _).symm
    _ = Saturated.retype two (x.push n) := by rw [Saturated.pushSame x m n same]

theorem interpretation_fixed {P G Q H} {k : History S N Q H}
    (e : Assignment k P G) (f : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N G) :
    interpretation (.fixed f) e = fixedInterpretation e f := rfl

theorem Saturated.retype_factCandidate {P G} {k : History S N P G}
    {f f' : Equational.Fact S N G} (eq : Formula.fact f = Formula.fact f') :
    Saturated.retype eq (Candidates.factCandidate (h := k) (f := f)) =
      Candidates.factCandidate (h := k) (f := f') :=
  Candidates.factCandidate_retype eq

theorem interpretation_pred {P G K Q H} {k : History S N Q H}
    (i : Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Slot P K)
    (args : Substitution S K G) (e : Assignment k P G) :
    interpretation (.pred i args) e =
      Saturated.retype (argumentMapApply (h := k)
        (args := composeSubstitution args e.terms) (a := (e.values i).label))
        ((e.values i).candidateAt k
          (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap
            (S := S) (N := N) k K (composeSubstitution args e.terms))) := rfl

theorem interpretation_tensor {P G Q H} {k : History S N Q H}
    (a b : Formula S N P G) (e : Assignment k P G) :
    interpretation (.tensor a b) e =
      Candidates.tensor (interpretation a e) (interpretation b e) := rfl

theorem interpretation_lolli {P G Q H} {k : History S N Q H}
    (a b : Formula S N P G) (e : Assignment k P G) :
    interpretation (.lolli a b) e =
      Candidates.implication (interpretation a e) (interpretation b e) := rfl

theorem interpretation_conj {P G Q H} {k : History S N Q H}
    (a b : Formula S N P G) (e : Assignment k P G) :
    interpretation (.conj a b) e =
      Candidates.conjunction (interpretation a e) (interpretation b e) := rfl

theorem interpretation_plus {P G Q H} {k : History S N Q H}
    (a b : Formula S N P G) (e : Assignment k P G) :
    interpretation (.plus a b) e =
      Candidates.disjunction (interpretation a e) (interpretation b e) := rfl

theorem interpretation_bang {P G Q H} {k : History S N Q H}
    (a : Formula S N P G) (e : Assignment k P G) :
    interpretation (.bang a) e = Candidates.exponential (interpretation a e) := rfl

theorem interpretation_all {P G Q H} {k : History S N Q H}
    (s : Ty S.arity) (a : Formula S N P (s :: G)) (e : Assignment k P G) :
    interpretation (.all s a) e =
      Candidates.universal
        (Saturated.retype (e.applyEigenTerm (s := s) a)
          (interpretation a (e.eigenTerm s))) := rfl

theorem interpretation_congr {P G Q H} {k : History S N Q H}
    {e f : Assignment k P G} (same : e = f) (a : Formula S N P G) :
    interpretation a e =
      Saturated.retype (congrArg (fun g : Assignment k P G => g.apply a) same.symm)
        (interpretation a f) := by
  cases same
  rfl

theorem interpretation_ex {P G Q H} {k : History S N Q H}
    (s : Ty S.arity) (a : Formula S N P (s :: G)) (e : Assignment k P G) :
    interpretation (.ex s a) e =
      Candidates.existential fun t =>
        Saturated.retype (e.applyTerm (s := s) a t)
          (interpretation a (e.term t)) := rfl

theorem interpretation_nabla {P G Q H} {k : History S N Q H}
    (s : Ty S.arity) (allowed : List.Mem s N)
    (a : Formula S N P (s :: G)) (e : Assignment k P G) :
    interpretation (.nabla s allowed a) e =
      Saturated.retype (e.applyNabla (s := s) allowed a).symm
        (Candidates.block (interpretation a (e.fresh s allowed))) := rfl

theorem interpretation_allPred {P G Q H K} {k : History S N Q H}
    (a : Formula S N (K :: P) G) (e : Assignment k P G) :
    interpretation (.allPred K a) e =
      Candidates.universalPredicate
        (Saturated.retype (e.formalApply K a) (interpretation a (e.formal K))) := rfl

theorem interpretation_exPred {P G Q H K} {k : History S N Q H}
    (a : Formula S N (K :: P) G) (e : Assignment k P G) :
    interpretation (.exPred K a) e =
      Candidates.existentialPredicate (fun p : Parameter k K => p.label)
        (fun p => Saturated.retype (e.applyPredicate a p)
          (interpretation a (e.predicate p))) := rfl

theorem Saturated.retype_bang {P G} {h : History S N P G}
    {a b : Formula S N P G} (eq : a = b) (x : Saturated h a) :
    Saturated.retype (congrArg Formula.bang eq) (Candidates.exponential x) =
      Candidates.exponential (Saturated.retype eq x) := by
  cases eq
  rfl

theorem Saturated.retype_tensor {P G} {h : History S N P G}
    {a a' b b' : Formula S N P G} (one : a = a') (two : b = b')
    (x : Saturated h a) (y : Saturated h b) :
    Saturated.retype (pairCongr Formula.tensor one two) (Candidates.tensor x y) =
      Candidates.tensor (Saturated.retype one x) (Saturated.retype two y) := by
  cases one
  cases two
  rfl

theorem Saturated.retype_lolli {P G} {h : History S N P G}
    {a a' b b' : Formula S N P G} (one : a = a') (two : b = b')
    (x : Saturated h a) (y : Saturated h b) :
    Saturated.retype (pairCongr Formula.lolli one two) (Candidates.implication x y) =
      Candidates.implication (Saturated.retype one x) (Saturated.retype two y) := by
  cases one
  cases two
  rfl

theorem Saturated.retype_conj {P G} {h : History S N P G}
    {a a' b b' : Formula S N P G} (one : a = a') (two : b = b')
    (x : Saturated h a) (y : Saturated h b) :
    Saturated.retype (pairCongr Formula.conj one two) (Candidates.conjunction x y) =
      Candidates.conjunction (Saturated.retype one x) (Saturated.retype two y) := by
  cases one
  cases two
  rfl

theorem Saturated.retype_plus {P G} {h : History S N P G}
    {a a' b b' : Formula S N P G} (one : a = a') (two : b = b')
    (x : Saturated h a) (y : Saturated h b) :
    Saturated.retype (pairCongr Formula.plus one two) (Candidates.disjunction x y) =
      Candidates.disjunction (Saturated.retype one x) (Saturated.retype two y) := by
  cases one
  cases two
  rfl

theorem allEqualInjective {P G s} {a b : Formula S N P (s :: G)}
    (eq : Formula.all s a = Formula.all s b) : a = b := by
  cases eq
  rfl

theorem Saturated.retype_universal {P G s} {h : History S N P G}
    {a b : Formula S N P (s :: G)} (outer : Formula.all s a = Formula.all s b)
    (x : Saturated (.ordinary s h) a) :
    Saturated.retype outer (Candidates.universal x) =
      Candidates.universal (Saturated.retype (allEqualInjective outer) x) := by
  cases outer
  rfl

theorem exEqualInjective {P G s} {a b : Formula S N P (s :: G)}
    (eq : Formula.ex s a = Formula.ex s b) : a = b := by
  cases eq
  rfl

theorem instantiateTermEqual {P G s} {a b : Formula S N P (s :: G)}
    (eq : a = b) (t : Term S G s) : a.instantiateTerm t = b.instantiateTerm t := by
  cases eq
  rfl

theorem Saturated.retype_existential {P G s} {h : History S N P G}
    {a b : Formula S N P (s :: G)} (outer : Formula.ex s a = Formula.ex s b)
    (x : (t : Term S G s) -> Saturated h (a.instantiateTerm t)) :
    Saturated.retype outer (Candidates.existential x) =
      Candidates.existential (fun t => Saturated.retype
        (instantiateTermEqual (exEqualInjective outer) t) (x t)) := by
  cases outer
  rfl

theorem Saturated.retype_nabla {P G s} {h : History S N P G}
    {allowed : List.Mem s N} {a b : Formula S N P (s :: G)} (eq : a = b)
    (x : Saturated (.fresh s allowed h) a) :
    Saturated.retype (congrArg (Formula.nabla s allowed) eq) (Candidates.block x) =
      Candidates.block (Saturated.retype eq x) := by
  cases eq
  rfl

theorem allPredEqualInjective {P G K} {a b : Formula S N (K :: P) G}
    (eq : Formula.allPred K a = Formula.allPred K b) : a = b := by
  cases eq
  rfl

theorem Saturated.retype_universalPredicate {P G K} {h : History S N P G}
    {a b : Formula S N (K :: P) G}
    (outer : Formula.allPred K a = Formula.allPred K b)
    (x : Saturated (.predicate K h) a) :
    Saturated.retype outer (Candidates.universalPredicate x) =
      Candidates.universalPredicate
        (Saturated.retype (allPredEqualInjective outer) x) := by
  cases outer
  rfl

theorem exPredEqualInjective {P G K} {a b : Formula S N (K :: P) G}
    (eq : Formula.exPred K a = Formula.exPred K b) : a = b := by
  cases eq
  rfl

theorem instantiatePredicateEqual {P G K} {a b : Formula S N (K :: P) G}
    (eq : a = b) (value : Formula S N P (K ++ G)) :
    a.instantiatePredicate value = b.instantiatePredicate value := by
  cases eq
  rfl

theorem Saturated.retype_existentialPredicate {P G K} {h : History S N P G}
    {a b : Formula S N (K :: P) G}
    (outer : Formula.exPred K a = Formula.exPred K b)
    (x : (p : Parameter h K) -> Saturated h (a.instantiatePredicate p.label)) :
    Saturated.retype outer
        (Candidates.existentialPredicate (fun p : Parameter h K => p.label) x) =
      Candidates.existentialPredicate (fun p : Parameter h K => p.label)
        (fun p => Saturated.retype
          (instantiatePredicateEqual (exPredEqualInjective outer) p.label) (x p)) := by
  cases outer
  rfl

theorem fixedInterpretation_one {P G Q H} {k : History S N Q H}
    (e : Assignment k P G) :
    fixedInterpretation e (.one : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N G) = one := rfl

theorem fixedInterpretation_atom {P G Q H} {k : History S N Q H}
    (e : Assignment k P G) (p : Scoped.PredicateSymbol S)
    (args : (i : Fin p.arity) -> Term S G (p.domain i)) :
    fixedInterpretation e (.atom p args) = cutFreeCandidate k (e.apply (.fixed (.atom p args))) := rfl

theorem fixedInterpretation_equal {P G Q H} {k : History S N Q H}
    (e : Assignment k P G) {s} (t u : Term S G s) :
    fixedInterpretation e (.equal t u) =
      factCandidate (h := k) (f := .equal (subst e.terms t) (subst e.terms u)) := rfl

theorem fixedInterpretation_fresh {P G Q H} {k : History S N Q H}
    (e : Assignment k P G) {s t} (allowed : List.Mem s N)
    (name : Term S G s) (value : Term S G t) :
    fixedInterpretation e (.fresh s allowed name value) =
      factCandidate (h := k)
        (f := .fresh allowed (subst e.terms name) (subst e.terms value)) := rfl

theorem fixedInterpretation_tensor {P G Q H} {k : History S N Q H}
    (e : Assignment k P G) (a b : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N G) :
    fixedInterpretation e (.tensor a b) =
      cutFreeCandidate k (e.apply (.fixed (.tensor a b))) := rfl

theorem fixedInterpretation_lolli {P G Q H} {k : History S N Q H}
    (e : Assignment k P G) (a b : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N G) :
    fixedInterpretation e (.lolli a b) =
      cutFreeCandidate k (e.apply (.fixed (.lolli a b))) := rfl

theorem fixedInterpretation_conj {P G Q H} {k : History S N Q H}
    (e : Assignment k P G) (a b : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N G) :
    fixedInterpretation e (.conj a b) =
      cutFreeCandidate k (e.apply (.fixed (.conj a b))) := rfl

theorem fixedInterpretation_plus {P G Q H} {k : History S N Q H}
    (e : Assignment k P G) (a b : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N G) :
    fixedInterpretation e (.plus a b) =
      cutFreeCandidate k (e.apply (.fixed (.plus a b))) := rfl

theorem fixedInterpretation_top {P G Q H} {k : History S N Q H}
    (e : Assignment k P G) :
    fixedInterpretation e (.top : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N G) =
      top := rfl

theorem fixedInterpretation_zero {P G Q H} {k : History S N Q H}
    (e : Assignment k P G) :
    fixedInterpretation e (.zero : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N G) =
      zero := rfl

theorem fixedInterpretation_bang {P G Q H} {k : History S N Q H}
    (e : Assignment k P G) (a : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N G) :
    fixedInterpretation e (.bang a) =
      cutFreeCandidate k (e.apply (.fixed (.bang a))) := rfl

theorem fixedInterpretation_all {P G Q H} {k : History S N Q H}
    (e : Assignment k P G) (s : Ty S.arity)
    (a : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N (s :: G)) :
    fixedInterpretation e (.all s a) =
      cutFreeCandidate k (e.apply (.fixed (.all s a))) := rfl

theorem fixedInterpretation_ex {P G Q H} {k : History S N Q H}
    (e : Assignment k P G) (s : Ty S.arity)
    (a : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N (s :: G)) :
    fixedInterpretation e (.ex s a) =
      cutFreeCandidate k (e.apply (.fixed (.ex s a))) := rfl

theorem fixedInterpretation_nabla {P G Q H} {k : History S N Q H}
    (e : Assignment k P G) (s : Ty S.arity) (allowed : List.Mem s N)
    (a : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N (s :: G)) :
    fixedInterpretation e (.nabla s allowed a) =
      cutFreeCandidate k (e.apply (.fixed (.nabla s allowed a))) := rfl

theorem fixedInterpretation_mu {P G Q H} {k : History S N Q H}
    (e : Assignment k P G) (R : List (List (Ty S.arity))) (K : List (Ty S.arity))
    (bodies : {J : List (Ty S.arity)} ->
      Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Slot R J ->
      Logic.HigherOrder.Nominal.Inductive.Positive.Pattern S N R true J)
    (slot : Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate.Slot R K)
    (args : Substitution S K G) :
    fixedInterpretation e (.mu bodies slot args) =
      cutFreeCandidate k (e.apply (.fixed (.mu bodies slot args))) := rfl

theorem interpretation_substitute_fixed {P G D Q H} {k : History S N Q H}
    (f : Logic.HigherOrder.Nominal.Inductive.Positive.Formula S N G)
    (sigma : Substitution S G D) (e : Assignment k P D) :
    interpretation (.fixed (Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula sigma f)) e =
      Saturated.retype (Assignment.applyRestrictTerms sigma e (.fixed f)).symm
        (interpretation (.fixed f) (e.restrictTerms sigma)) := by
  cases f with
  | one =>
    simp only [Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]
    rw [interpretation_fixed, fixedInterpretation_one, interpretation_fixed,
      fixedInterpretation_one]
    rw [Subsingleton.elim (Assignment.applyRestrictTerms sigma e (.fixed .one)).symm rfl]
    rfl
  | atom p args =>
    simp only [Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]
    rw [interpretation_fixed, fixedInterpretation_atom, interpretation_fixed,
      fixedInterpretation_atom]
    rw [Saturated.retype_cutFree]
    rfl
  | equal t u =>
    simp only [Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]
    rw [interpretation_fixed, fixedInterpretation_equal, interpretation_fixed,
      fixedInterpretation_equal]
    let fLeft : Equational.Fact S N H :=
      .equal (subst e.terms (subst sigma t)) (subst e.terms (subst sigma u))
    let fRight : Equational.Fact S N H :=
      .equal (subst (e.restrictTerms sigma).terms t)
        (subst (e.restrictTerms sigma).terms u)
    change Candidates.factCandidate (h := k) (f := fLeft) =
      Saturated.retype (Assignment.applyRestrictTerms sigma e (.fixed (.equal t u))).symm
        (Candidates.factCandidate (h := k) (f := fRight))
    have leftApply : e.apply (.fixed (.equal (subst sigma t) (subst sigma u))) =
        Formula.fact (P := Q) fLeft := by
      simpa only [fLeft, Formula.fact, Equational.Fact.substitute, Formula.substitute,
        Formula.replace] using
        e.applyFact (.equal (subst sigma t) (subst sigma u))
    have rightApply : (e.restrictTerms sigma).apply (.fixed (.equal t u)) =
        Formula.fact (P := Q) fRight := by
      simpa only [fRight, Assignment.restrictTerms, Formula.fact,
        Equational.Fact.substitute, Formula.substitute, Formula.replace] using
        (e.restrictTerms sigma).applyFact (.equal t u)
    cases leftApply
    cases rightApply
    have factEq : Formula.fact (P := Q) fLeft = Formula.fact (P := Q) fRight := by
      simp only [fLeft, fRight, Formula.fact, Assignment.restrictTerms,
        substComposition]
    have castEq : Assignment.applyRestrictTerms sigma e (.fixed (.equal t u)) = factEq :=
      Subsingleton.elim _ _
    rw [castEq]
    exact (Saturated.retype_factCandidate factEq.symm).symm
  | fresh s allowed n v =>
    simp only [Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]
    rw [interpretation_fixed, fixedInterpretation_fresh, interpretation_fixed,
      fixedInterpretation_fresh]
    let fLeft : Equational.Fact S N H :=
      .fresh allowed (subst e.terms (subst sigma n)) (subst e.terms (subst sigma v))
    let fRight : Equational.Fact S N H :=
      .fresh allowed (subst (e.restrictTerms sigma).terms n)
        (subst (e.restrictTerms sigma).terms v)
    change Candidates.factCandidate (h := k) (f := fLeft) =
      Saturated.retype
        (Assignment.applyRestrictTerms sigma e (.fixed (.fresh s allowed n v))).symm
        (Candidates.factCandidate (h := k) (f := fRight))
    have leftApply : e.apply (.fixed (.fresh s allowed (subst sigma n) (subst sigma v))) =
        Formula.fact (P := Q) fLeft := by
      simpa only [fLeft, Formula.fact, Equational.Fact.substitute, Formula.substitute,
        Formula.replace] using
        e.applyFact (.fresh allowed (subst sigma n) (subst sigma v))
    have rightApply : (e.restrictTerms sigma).apply (.fixed (.fresh s allowed n v)) =
        Formula.fact (P := Q) fRight := by
      simpa only [fRight, Assignment.restrictTerms, Formula.fact,
        Equational.Fact.substitute, Formula.substitute, Formula.replace] using
        (e.restrictTerms sigma).applyFact (.fresh allowed n v)
    cases leftApply
    cases rightApply
    have factEq : Formula.fact (P := Q) fLeft = Formula.fact (P := Q) fRight := by
      simp only [fLeft, fRight, Formula.fact, Assignment.restrictTerms,
        substComposition]
    have castEq : Assignment.applyRestrictTerms sigma e (.fixed (.fresh s allowed n v)) = factEq :=
      Subsingleton.elim _ _
    rw [castEq]
    exact (Saturated.retype_factCandidate factEq.symm).symm
  | tensor a b =>
    simp only [Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]
    rw [interpretation_fixed, fixedInterpretation_tensor, interpretation_fixed,
      fixedInterpretation_tensor]
    rw [Saturated.retype_cutFree]
    rfl
  | lolli a b =>
    simp only [Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]
    rw [interpretation_fixed, fixedInterpretation_lolli, interpretation_fixed,
      fixedInterpretation_lolli]
    rw [Saturated.retype_cutFree]
    rfl
  | conj a b =>
    simp only [Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]
    rw [interpretation_fixed, fixedInterpretation_conj, interpretation_fixed,
      fixedInterpretation_conj]
    rw [Saturated.retype_cutFree]
    rfl
  | plus a b =>
    simp only [Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]
    rw [interpretation_fixed, fixedInterpretation_plus, interpretation_fixed,
      fixedInterpretation_plus]
    rw [Saturated.retype_cutFree]
    rfl
  | top =>
    simp only [Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]
    rw [interpretation_fixed, fixedInterpretation_top, interpretation_fixed,
      fixedInterpretation_top]
    rw [Subsingleton.elim
      (Assignment.applyRestrictTerms sigma e (.fixed .top)).symm rfl]
    rfl
  | zero =>
    simp only [Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]
    rw [interpretation_fixed, fixedInterpretation_zero, interpretation_fixed,
      fixedInterpretation_zero]
    rw [Subsingleton.elim
      (Assignment.applyRestrictTerms sigma e (.fixed .zero)).symm rfl]
    rfl
  | bang a =>
    simp only [Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]
    rw [interpretation_fixed, fixedInterpretation_bang, interpretation_fixed,
      fixedInterpretation_bang]
    rw [Saturated.retype_cutFree]
    rfl
  | all s a =>
    simp only [Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]
    rw [interpretation_fixed, fixedInterpretation_all, interpretation_fixed,
      fixedInterpretation_all]
    rw [Saturated.retype_cutFree]
    rfl
  | ex s a =>
    simp only [Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]
    rw [interpretation_fixed, fixedInterpretation_ex, interpretation_fixed,
      fixedInterpretation_ex]
    rw [Saturated.retype_cutFree]
    rfl
  | nabla s allowed a =>
    simp only [Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]
    rw [interpretation_fixed, fixedInterpretation_nabla, interpretation_fixed,
      fixedInterpretation_nabla]
    rw [Saturated.retype_cutFree]
    rfl
  | mu bodies i args =>
    simp only [Logic.HigherOrder.Nominal.Inductive.Positive.substituteFormula]
    rw [interpretation_fixed, fixedInterpretation_mu, interpretation_fixed,
      fixedInterpretation_mu]
    rw [Saturated.retype_cutFree]
    rfl

theorem interpretation_substitute {P G D Q H} {k : History S N Q H}
    (a : Formula S N P G) (sigma : Substitution S G D)
    (e : Assignment k P D) :
    interpretation (a.substitute sigma) e =
      Saturated.retype (Assignment.applyRestrictTerms sigma e a).symm
        (interpretation a (e.restrictTerms sigma)) := by
  induction a generalizing D Q H with
  | fixed f => exact interpretation_substitute_fixed f sigma e
  | pred i args =>
    rename_i P0 G0 Kp
    simp only [Formula.substitute]
    rw [interpretation_pred]
    rw [interpretation_pred]
    let m1 := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap
      (S := S) (N := N) k Kp
      (composeSubstitution (composeSubstitution args sigma) e.terms)
    let m2 := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMap
      (S := S) (N := N) k Kp
      (composeSubstitution args (composeSubstitution sigma e.terms))
    change Saturated.retype (argumentMapApply (h := k)
        (args := composeSubstitution (composeSubstitution args sigma) e.terms)
        (a := (e.values i).label))
        ((e.values i).candidateAt k m1) =
      Saturated.retype (Assignment.applyRestrictTerms sigma e (.pred i args)).symm
        (Saturated.retype (argumentMapApply (h := k)
          (args := composeSubstitution args (composeSubstitution sigma e.terms))
          (a := (e.values i).label))
          ((e.values i).candidateAt k m2))
    have same : m1.SameSubstitution m2 := by
      constructor
      . change @Eq (Substitution S (Kp ++ H) H) m1.terms m2.terms
        rw [Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapTerms,
          Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapTerms]
        rw [Logic.HigherOrder.Nominal.Inductive.Positive.argsComposition args sigma e.terms]
      . change @Eq (Replacement S N Q Q H) m1.predicates m2.predicates
        rw [Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapPredicates,
          Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.argumentMapPredicates]
    have one : m1.apply (e.values i).label =
        e.apply ((Formula.pred i args).substitute sigma) := by
      change m1.apply (e.values i).label =
        (e.values i).label.openArguments
          (composeSubstitution (composeSubstitution args sigma) e.terms)
      exact argumentMapApply (h := k)
        (args := composeSubstitution (composeSubstitution args sigma) e.terms)
        (a := (e.values i).label)
    have inner : m2.apply (e.values i).label =
        (e.restrictTerms sigma).apply (Formula.pred i args) := by
      change m2.apply (e.values i).label =
        (e.values i).label.openArguments
          (composeSubstitution args (composeSubstitution sigma e.terms))
      exact argumentMapApply (h := k)
        (args := composeSubstitution args (composeSubstitution sigma e.terms))
        (a := (e.values i).label)
    have outer : (e.restrictTerms sigma).apply (Formula.pred i args) =
        e.apply ((Formula.pred i args).substitute sigma) :=
      (Assignment.applyRestrictTerms sigma e (.pred i args)).symm
    rw [show (Assignment.applyRestrictTerms sigma e (.pred i args)).symm = outer from
      Subsingleton.elim _ _]
    rw [show argumentMapApply (h := k)
        (args := composeSubstitution args (composeSubstitution sigma e.terms))
        (a := (e.values i).label) = inner from Subsingleton.elim _ _]
    rw [Saturated.retype_trans inner outer]
    rw [show argumentMapApply (h := k)
        (args := composeSubstitution (composeSubstitution args sigma) e.terms)
        (a := (e.values i).label) = one from Subsingleton.elim _ _]
    exact (e.values i).retype_same m1 m2 same one
      (inner.trans outer)
  | tensor a b iha ihb =>
    change interpretation (.tensor (a.substitute sigma) (b.substitute sigma)) e =
      Saturated.retype (Assignment.applyRestrictTerms sigma e (.tensor a b)).symm
        (interpretation (.tensor a b) (e.restrictTerms sigma))
    rw [interpretation_tensor, interpretation_tensor]
    let one := (Assignment.applyRestrictTerms sigma e a).symm
    let two := (Assignment.applyRestrictTerms sigma e b).symm
    change Candidates.tensor (interpretation (a.substitute sigma) e)
        (interpretation (b.substitute sigma) e) =
      Saturated.retype (pairCongr Formula.tensor one two)
        (Candidates.tensor (interpretation a (e.restrictTerms sigma))
          (interpretation b (e.restrictTerms sigma)))
    rw [Saturated.retype_tensor]
    rw [iha sigma e, ihb sigma e]
  | lolli a b iha ihb =>
    change interpretation (.lolli (a.substitute sigma) (b.substitute sigma)) e =
      Saturated.retype (Assignment.applyRestrictTerms sigma e (.lolli a b)).symm
        (interpretation (.lolli a b) (e.restrictTerms sigma))
    rw [interpretation_lolli, interpretation_lolli]
    let one := (Assignment.applyRestrictTerms sigma e a).symm
    let two := (Assignment.applyRestrictTerms sigma e b).symm
    change Candidates.implication (interpretation (a.substitute sigma) e)
        (interpretation (b.substitute sigma) e) =
      Saturated.retype (pairCongr Formula.lolli one two)
        (Candidates.implication (interpretation a (e.restrictTerms sigma))
          (interpretation b (e.restrictTerms sigma)))
    rw [Saturated.retype_lolli]
    rw [iha sigma e, ihb sigma e]
  | conj a b iha ihb =>
    change interpretation (.conj (a.substitute sigma) (b.substitute sigma)) e =
      Saturated.retype (Assignment.applyRestrictTerms sigma e (.conj a b)).symm
        (interpretation (.conj a b) (e.restrictTerms sigma))
    rw [interpretation_conj, interpretation_conj]
    let one := (Assignment.applyRestrictTerms sigma e a).symm
    let two := (Assignment.applyRestrictTerms sigma e b).symm
    change Candidates.conjunction (interpretation (a.substitute sigma) e)
        (interpretation (b.substitute sigma) e) =
      Saturated.retype (pairCongr Formula.conj one two)
        (Candidates.conjunction (interpretation a (e.restrictTerms sigma))
          (interpretation b (e.restrictTerms sigma)))
    rw [Saturated.retype_conj]
    rw [iha sigma e, ihb sigma e]
  | plus a b iha ihb =>
    change interpretation (.plus (a.substitute sigma) (b.substitute sigma)) e =
      Saturated.retype (Assignment.applyRestrictTerms sigma e (.plus a b)).symm
        (interpretation (.plus a b) (e.restrictTerms sigma))
    rw [interpretation_plus, interpretation_plus]
    let one := (Assignment.applyRestrictTerms sigma e a).symm
    let two := (Assignment.applyRestrictTerms sigma e b).symm
    change Candidates.disjunction (interpretation (a.substitute sigma) e)
        (interpretation (b.substitute sigma) e) =
      Saturated.retype (pairCongr Formula.plus one two)
        (Candidates.disjunction (interpretation a (e.restrictTerms sigma))
          (interpretation b (e.restrictTerms sigma)))
    rw [Saturated.retype_plus]
    rw [iha sigma e, ihb sigma e]
  | bang a iha =>
    change interpretation (.bang (a.substitute sigma)) e =
      Saturated.retype (Assignment.applyRestrictTerms sigma e (.bang a)).symm
        (interpretation (.bang a) (e.restrictTerms sigma))
    rw [interpretation_bang, interpretation_bang]
    let one := (Assignment.applyRestrictTerms sigma e a).symm
    change Candidates.exponential (interpretation (a.substitute sigma) e) =
      Saturated.retype (congrArg Formula.bang one)
        (Candidates.exponential (interpretation a (e.restrictTerms sigma)))
    rw [Saturated.retype_bang, iha sigma e]
  | all s a iha =>
    change interpretation (.all s (a.substitute (liftSubstitution s sigma))) e =
      Saturated.retype (Assignment.applyRestrictTerms sigma e (.all s a)).symm
        (interpretation (.all s a) (e.restrictTerms sigma))
    rw [interpretation_all, interpretation_all]
    have bodyEq : (e.restrictTerms sigma).termBody a =
        e.termBody (a.substitute (liftSubstitution s sigma)) := by
      unfold Assignment.termBody Assignment.restrictTerms
      rw [Formula.substituteComposition,
        Logic.HigherOrder.Nominal.Scoped.liftComposition]
      rfl
    have outerAll : Formula.all s ((e.restrictTerms sigma).termBody a) =
        Formula.all s (e.termBody (a.substitute (liftSubstitution s sigma))) := by
      change (e.restrictTerms sigma).apply (Formula.all s a) =
        e.apply ((Formula.all s a).substitute sigma)
      exact (Assignment.applyRestrictTerms sigma e (.all s a)).symm
    change Candidates.universal
        (Saturated.retype (e.applyEigenTerm (s := s)
          (a.substitute (liftSubstitution s sigma)))
          (interpretation (a.substitute (liftSubstitution s sigma)) (e.eigenTerm s))) =
      Saturated.retype outerAll
        (Candidates.universal
          (Saturated.retype ((e.restrictTerms sigma).applyEigenTerm (s := s) a)
            (interpretation a ((e.restrictTerms sigma).eigenTerm s))))
    rw [Saturated.retype_universal outerAll]
    apply congrArg Candidates.universal
    rw [show allEqualInjective outerAll = bodyEq from Subsingleton.elim _ _]
    let castSub := (Assignment.applyRestrictTerms (liftSubstitution s sigma)
      (e.eigenTerm s) a).symm
    let castLeft := e.applyEigenTerm (s := s)
      (a.substitute (liftSubstitution s sigma))
    let castRight := (e.restrictTerms sigma).applyEigenTerm (s := s) a
    let sameAssignment := Assignment.restrictTermsEigenTerm (s := s) sigma e
    let castAssignment : ((e.restrictTerms sigma).eigenTerm s).apply a =
        ((e.eigenTerm s).restrictTerms (liftSubstitution s sigma)).apply a :=
      congrArg (fun g => g.apply a) sameAssignment.symm
    have recursive := iha (liftSubstitution s sigma) (e.eigenTerm s)
    calc
      Saturated.retype castLeft
          (interpretation (a.substitute (liftSubstitution s sigma)) (e.eigenTerm s)) =
          Saturated.retype castLeft
            (Saturated.retype castSub
              (interpretation a ((e.eigenTerm s).restrictTerms
                (liftSubstitution s sigma)))) := by rw [recursive]
      _ = Saturated.retype (castSub.trans castLeft)
            (interpretation a ((e.eigenTerm s).restrictTerms
              (liftSubstitution s sigma))) :=
          Saturated.retype_trans castSub castLeft _
      _ = Saturated.retype (castSub.trans castLeft)
            (Saturated.retype castAssignment
              (interpretation a ((e.restrictTerms sigma).eigenTerm s))) := by
          exact congrArg (Saturated.retype (castSub.trans castLeft))
            (interpretation_congr sameAssignment a)
      _ = Saturated.retype (castAssignment.trans (castSub.trans castLeft))
            (interpretation a ((e.restrictTerms sigma).eigenTerm s)) :=
          Saturated.retype_trans castAssignment (castSub.trans castLeft) _
      _ = Saturated.retype (castRight.trans bodyEq)
            (interpretation a ((e.restrictTerms sigma).eigenTerm s)) :=
          Saturated.retype_proofIrrel _ _ _
      _ = Saturated.retype bodyEq
            (Saturated.retype castRight
              (interpretation a ((e.restrictTerms sigma).eigenTerm s))) :=
          (Saturated.retype_trans castRight bodyEq _).symm
  | ex s a iha =>
    change interpretation (.ex s (a.substitute (liftSubstitution s sigma))) e =
      Saturated.retype (Assignment.applyRestrictTerms sigma e (.ex s a)).symm
        (interpretation (.ex s a) (e.restrictTerms sigma))
    rw [interpretation_ex, interpretation_ex]
    have bodyEq : (e.restrictTerms sigma).termBody a =
        e.termBody (a.substitute (liftSubstitution s sigma)) := by
      unfold Assignment.termBody Assignment.restrictTerms
      rw [Formula.substituteComposition,
        Logic.HigherOrder.Nominal.Scoped.liftComposition]
      rfl
    have outerEx : Formula.ex s ((e.restrictTerms sigma).termBody a) =
        Formula.ex s (e.termBody (a.substitute (liftSubstitution s sigma))) := by
      change (e.restrictTerms sigma).apply (Formula.ex s a) =
        e.apply ((Formula.ex s a).substitute sigma)
      exact (Assignment.applyRestrictTerms sigma e (.ex s a)).symm
    change Candidates.existential (fun t =>
        Saturated.retype (e.applyTerm (s := s)
          (a.substitute (liftSubstitution s sigma)) t)
          (interpretation (a.substitute (liftSubstitution s sigma)) (e.term t))) =
      Saturated.retype outerEx
        (Candidates.existential fun t =>
          Saturated.retype ((e.restrictTerms sigma).applyTerm (s := s) a t)
            (interpretation a ((e.restrictTerms sigma).term t)))
    rw [Saturated.retype_existential outerEx]
    apply congrArg Candidates.existential
    funext t
    let castSub := (Assignment.applyRestrictTerms (liftSubstitution s sigma)
      (e.term t) a).symm
    let castLeft := e.applyTerm (s := s)
      (a.substitute (liftSubstitution s sigma)) t
    let castRight := (e.restrictTerms sigma).applyTerm (s := s) a t
    let sameAssignment := Assignment.restrictTermsTerm (s := s) sigma e t
    let castAssignment : ((e.restrictTerms sigma).term t).apply a =
        ((e.term t).restrictTerms (liftSubstitution s sigma)).apply a :=
      congrArg (fun g => g.apply a) sameAssignment.symm
    have recursive := iha (liftSubstitution s sigma) (e.term t)
    calc
      Saturated.retype castLeft
          (interpretation (a.substitute (liftSubstitution s sigma)) (e.term t)) =
          Saturated.retype castLeft
            (Saturated.retype castSub
              (interpretation a ((e.term t).restrictTerms
                (liftSubstitution s sigma)))) := by rw [recursive]
      _ = Saturated.retype (castSub.trans castLeft)
            (interpretation a ((e.term t).restrictTerms
              (liftSubstitution s sigma))) :=
          Saturated.retype_trans castSub castLeft _
      _ = Saturated.retype (castSub.trans castLeft)
            (Saturated.retype castAssignment
              (interpretation a ((e.restrictTerms sigma).term t))) := by
          exact congrArg (Saturated.retype (castSub.trans castLeft))
            (interpretation_congr sameAssignment a)
      _ = Saturated.retype (castAssignment.trans (castSub.trans castLeft))
            (interpretation a ((e.restrictTerms sigma).term t)) :=
          Saturated.retype_trans castAssignment (castSub.trans castLeft) _
      _ = Saturated.retype
            (castRight.trans
              (instantiateTermEqual (exEqualInjective outerEx) t))
            (interpretation a ((e.restrictTerms sigma).term t)) :=
          Saturated.retype_proofIrrel _ _ _
      _ = Saturated.retype
            (instantiateTermEqual (exEqualInjective outerEx) t)
            (Saturated.retype castRight
              (interpretation a ((e.restrictTerms sigma).term t))) :=
          (Saturated.retype_trans castRight
            (instantiateTermEqual (exEqualInjective outerEx) t) _).symm
  | nabla s allowed a iha =>
    change interpretation (.nabla s allowed
        (a.substitute (liftSubstitution s sigma))) e =
      Saturated.retype (Assignment.applyRestrictTerms sigma e (.nabla s allowed a)).symm
        (interpretation (.nabla s allowed a) (e.restrictTerms sigma))
    rw [interpretation_nabla, interpretation_nabla]
    let subCast := (e.applyNabla (s := s) allowed
      (a.substitute (liftSubstitution s sigma))).symm
    let innerCast := ((e.restrictTerms sigma).applyNabla (s := s) allowed a).symm
    let outerCast := (Assignment.applyRestrictTerms sigma e
      (.nabla s allowed a)).symm
    rw [Saturated.retype_trans
      ((e.restrictTerms sigma).applyNabla (s := s) allowed a).symm
      (Assignment.applyRestrictTerms sigma e (.nabla s allowed a)).symm]
    let raw : (e.fresh s allowed).apply
          (a.substitute (liftSubstitution s sigma)) =
        ((e.fresh s allowed).restrictTerms (liftSubstitution s sigma)).apply a :=
      Assignment.applyRestrictTerms (liftSubstitution s sigma)
        (e.fresh s allowed) a
    let sameAssignment := Assignment.restrictTermsFresh allowed sigma e
    let fromRestrict : ((e.fresh s allowed).restrictTerms
          (liftSubstitution s sigma)).apply a =
        ((e.restrictTerms sigma).fresh s allowed).apply a :=
      congrArg (fun g => g.apply a) sameAssignment
    let bodyEq : ((e.restrictTerms sigma).fresh s allowed).apply a =
        (e.fresh s allowed).apply
          (a.substitute (liftSubstitution s sigma)) :=
      (raw.trans fromRestrict).symm
    let bridge : e.apply ((Formula.nabla s allowed a).substitute sigma) =
        e.apply (Formula.nabla s allowed
          (a.substitute (liftSubstitution s sigma))) := rfl
    let jfull : Formula.nabla s allowed
          (((e.restrictTerms sigma).fresh s allowed).apply a) =
        e.apply (Formula.nabla s allowed
          (a.substitute (liftSubstitution s sigma))) :=
      innerCast.trans (outerCast.trans bridge)
    rw [show ((e.restrictTerms sigma).applyNabla (s := s) allowed a).symm.trans
          (Assignment.applyRestrictTerms sigma e (.nabla s allowed a)).symm = jfull from
      Subsingleton.elim _ _]
    rw [show (e.applyNabla (s := s) allowed
          (a.substitute (liftSubstitution s sigma))).symm = subCast from
      Subsingleton.elim _ _]
    change Saturated.retype subCast
        (Candidates.block
          (interpretation (a.substitute (liftSubstitution s sigma))
            (e.fresh s allowed))) =
      Saturated.retype jfull
        (Candidates.block
          (interpretation a ((e.restrictTerms sigma).fresh s allowed)))
    let jNabla := jfull.trans subCast.symm
    have expand := Saturated.retype_trans jNabla subCast
      (Candidates.block
        (interpretation a ((e.restrictTerms sigma).fresh s allowed)))
    rw [show jNabla.trans subCast = jfull from Subsingleton.elim _ _] at expand
    rw [<- expand]
    apply congrArg (Saturated.retype subCast)
    let outerNabla := congrArg (Formula.nabla s allowed) bodyEq
    rw [show jNabla = outerNabla from Subsingleton.elim _ _]
    rw [Saturated.retype_nabla bodyEq]
    apply congrArg Candidates.block
    let castSub := (Assignment.applyRestrictTerms (liftSubstitution s sigma)
      (e.fresh s allowed) a).symm
    let castAssignment : ((e.restrictTerms sigma).fresh s allowed).apply a =
        ((e.fresh s allowed).restrictTerms
          (liftSubstitution s sigma)).apply a :=
      congrArg (fun g => g.apply a) sameAssignment.symm
    have recursive := iha (liftSubstitution s sigma) (e.fresh s allowed)
    calc
      interpretation (a.substitute (liftSubstitution s sigma))
          (e.fresh s allowed) =
          Saturated.retype castSub
            (interpretation a ((e.fresh s allowed).restrictTerms
              (liftSubstitution s sigma))) := recursive
      _ = Saturated.retype castSub
            (Saturated.retype castAssignment
              (interpretation a ((e.restrictTerms sigma).fresh s allowed))) := by
          exact congrArg (Saturated.retype castSub)
            (interpretation_congr sameAssignment a)
      _ = Saturated.retype (castAssignment.trans castSub)
            (interpretation a ((e.restrictTerms sigma).fresh s allowed)) :=
          Saturated.retype_trans castAssignment castSub _
      _ = Saturated.retype bodyEq
            (interpretation a ((e.restrictTerms sigma).fresh s allowed)) :=
          Saturated.retype_proofIrrel _ _ _
  | allPred K a iha =>
    change interpretation (.allPred K (a.substitute sigma)) e =
      Saturated.retype (Assignment.applyRestrictTerms sigma e (.allPred K a)).symm
        (interpretation (.allPred K a) (e.restrictTerms sigma))
    rw [interpretation_allPred, interpretation_allPred]
    have bodyEq : (e.restrictTerms sigma).predicateBody a =
        e.predicateBody (a.substitute sigma) := by
      unfold Assignment.predicateBody Assignment.restrictTerms
      rw [Formula.substituteComposition]
      rfl
    have outerAllPred : Formula.allPred K ((e.restrictTerms sigma).predicateBody a) =
        Formula.allPred K (e.predicateBody (a.substitute sigma)) := by
      change (e.restrictTerms sigma).apply (Formula.allPred K a) =
        e.apply ((Formula.allPred K a).substitute sigma)
      exact (Assignment.applyRestrictTerms sigma e (.allPred K a)).symm
    change Candidates.universalPredicate
        (Saturated.retype (e.formalApply K (a.substitute sigma))
          (interpretation (a.substitute sigma) (e.formal K))) =
      Saturated.retype outerAllPred
        (Candidates.universalPredicate
          (Saturated.retype ((e.restrictTerms sigma).formalApply K a)
            (interpretation a ((e.restrictTerms sigma).formal K))))
    rw [Saturated.retype_universalPredicate outerAllPred]
    apply congrArg Candidates.universalPredicate
    rw [show allPredEqualInjective outerAllPred = bodyEq from Subsingleton.elim _ _]
    let castSub := (Assignment.applyRestrictTerms sigma (e.formal K) a).symm
    let castLeft := e.formalApply K (a.substitute sigma)
    let castRight := (e.restrictTerms sigma).formalApply K a
    let sameAssignment := Assignment.restrictTermsFormal K sigma e
    let castAssignment : ((e.restrictTerms sigma).formal K).apply a =
        ((e.formal K).restrictTerms sigma).apply a :=
      congrArg (fun g => g.apply a) sameAssignment.symm
    have recursive := iha sigma (e.formal K)
    calc
      Saturated.retype castLeft
          (interpretation (a.substitute sigma) (e.formal K)) =
          Saturated.retype castLeft
            (Saturated.retype castSub
              (interpretation a ((e.formal K).restrictTerms sigma))) := by
          rw [recursive]
      _ = Saturated.retype (castSub.trans castLeft)
            (interpretation a ((e.formal K).restrictTerms sigma)) :=
          Saturated.retype_trans castSub castLeft _
      _ = Saturated.retype (castSub.trans castLeft)
            (Saturated.retype castAssignment
              (interpretation a ((e.restrictTerms sigma).formal K))) := by
          exact congrArg (Saturated.retype (castSub.trans castLeft))
            (interpretation_congr sameAssignment a)
      _ = Saturated.retype (castAssignment.trans (castSub.trans castLeft))
            (interpretation a ((e.restrictTerms sigma).formal K)) :=
          Saturated.retype_trans castAssignment (castSub.trans castLeft) _
      _ = Saturated.retype (castRight.trans bodyEq)
            (interpretation a ((e.restrictTerms sigma).formal K)) :=
          Saturated.retype_proofIrrel _ _ _
      _ = Saturated.retype bodyEq
            (Saturated.retype castRight
              (interpretation a ((e.restrictTerms sigma).formal K))) :=
          (Saturated.retype_trans castRight bodyEq _).symm
  | exPred K a iha =>
    change interpretation (.exPred K (a.substitute sigma)) e =
      Saturated.retype (Assignment.applyRestrictTerms sigma e (.exPred K a)).symm
        (interpretation (.exPred K a) (e.restrictTerms sigma))
    rw [interpretation_exPred, interpretation_exPred]
    have bodyEq : (e.restrictTerms sigma).predicateBody a =
        e.predicateBody (a.substitute sigma) := by
      unfold Assignment.predicateBody Assignment.restrictTerms
      rw [Formula.substituteComposition]
      rfl
    have outerExPred : Formula.exPred K ((e.restrictTerms sigma).predicateBody a) =
        Formula.exPred K (e.predicateBody (a.substitute sigma)) := by
      change (e.restrictTerms sigma).apply (Formula.exPred K a) =
        e.apply ((Formula.exPred K a).substitute sigma)
      exact (Assignment.applyRestrictTerms sigma e (.exPred K a)).symm
    change Candidates.existentialPredicate (fun p : Parameter k K => p.label)
        (fun p => Saturated.retype
          (e.applyPredicate (a.substitute sigma) p)
          (interpretation (a.substitute sigma) (e.predicate p))) =
      Saturated.retype outerExPred
        (Candidates.existentialPredicate (fun p : Parameter k K => p.label)
          (fun p => Saturated.retype
            ((e.restrictTerms sigma).applyPredicate a p)
            (interpretation a ((e.restrictTerms sigma).predicate p))))
    rw [Saturated.retype_existentialPredicate outerExPred]
    apply congrArg (Candidates.existentialPredicate
      (fun p : Parameter k K => p.label))
    funext p
    let castSub := (Assignment.applyRestrictTerms sigma (e.predicate p) a).symm
    let castLeft := e.applyPredicate (a.substitute sigma) p
    let castRight := (e.restrictTerms sigma).applyPredicate a p
    let sameAssignment := Assignment.restrictTermsPredicate sigma e p
    let castAssignment : ((e.restrictTerms sigma).predicate p).apply a =
        ((e.predicate p).restrictTerms sigma).apply a :=
      congrArg (fun g => g.apply a) sameAssignment.symm
    have recursive := iha sigma (e.predicate p)
    calc
      Saturated.retype castLeft
          (interpretation (a.substitute sigma) (e.predicate p)) =
          Saturated.retype castLeft
            (Saturated.retype castSub
              (interpretation a ((e.predicate p).restrictTerms sigma))) := by
          rw [recursive]
      _ = Saturated.retype (castSub.trans castLeft)
            (interpretation a ((e.predicate p).restrictTerms sigma)) :=
          Saturated.retype_trans castSub castLeft _
      _ = Saturated.retype (castSub.trans castLeft)
            (Saturated.retype castAssignment
              (interpretation a ((e.restrictTerms sigma).predicate p))) := by
          exact congrArg (Saturated.retype (castSub.trans castLeft))
            (interpretation_congr sameAssignment a)
      _ = Saturated.retype (castAssignment.trans (castSub.trans castLeft))
            (interpretation a ((e.restrictTerms sigma).predicate p)) :=
          Saturated.retype_trans castAssignment (castSub.trans castLeft) _
      _ = Saturated.retype
            (castRight.trans
              (instantiatePredicateEqual (exPredEqualInjective outerExPred) p.label))
            (interpretation a ((e.restrictTerms sigma).predicate p)) :=
          Saturated.retype_proofIrrel _ _ _
      _ = Saturated.retype
            (instantiatePredicateEqual (exPredEqualInjective outerExPred) p.label)
            (Saturated.retype castRight
              (interpretation a ((e.restrictTerms sigma).predicate p))) :=
          (Saturated.retype_trans castRight
            (instantiatePredicateEqual (exPredEqualInjective outerExPred) p.label) _).symm

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Interpretation
