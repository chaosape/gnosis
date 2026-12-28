import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ClosedGenericCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.UniversalCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ExistentialCandidates
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InterpretationReplacement

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Interpretation

open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates

private theorem Tree.retype_retype {mode P G} {h : History S N P G}
    {g : Context S N P G} {a b c : Formula S N P G}
    (p : Tree mode h g a) (one : a = b) (two : b = c) :
    (p.retype rfl one).retype rfl two = p.retype rfl (one.trans two) := by
  cases one
  cases two
  rfl

private theorem terminatingCandidate_retype {P G} {h : History S N P G}
    {a b : Formula S N P G} (eq : a = b) :
    Saturated.retype eq (Candidates.terminatingCandidate h a) =
      Candidates.terminatingCandidate h b := by
  cases eq
  rfl

private theorem closedAssignment_eigenTerm_eq {G s} (h : History S N [] G) :
    (closedAssignment h).eigenTerm s = closedAssignment (.ordinary s h) := by
  apply Assignment.ext
  . intro A v
    cases v <;> rfl
  . intro K i
    cases i

theorem closedCandidate_all {G s} (h : History S N [] G)
    (a : Formula S N [] (s :: G)) :
    closedCandidate h (.all s a) =
      Candidates.universal (closedCandidate (.ordinary s h) a) := by
  let e := closedAssignment h
  let f := closedAssignment (.ordinary s h)
  have assignEq : e.eigenTerm s = f := closedAssignment_eigenTerm_eq h
  let bodyEq : ((e.eigenTerm s).apply a) = f.apply a :=
    congrArg (fun assignment => assignment.apply a) assignEq
  let world := closedAssignment_apply h (.all s a)
  let bodyWorld : e.termBody a = a := by
    exact allEqualInjective world
  let inner := e.applyEigenTerm (s := s) a
  let bodyPath : f.apply a = e.termBody a := bodyEq.symm.trans inner
  have innerRewrite :
      Saturated.retype inner (interpretation a (e.eigenTerm s)) =
        Saturated.retype bodyPath (interpretation a f) := by
    rw [interpretation_congr assignEq a]
    rw [<- Saturated.retype_trans bodyEq.symm inner]
  unfold closedCandidate
  rw [interpretation]
  change Saturated.retype world
      (Candidates.universal
        (Saturated.retype (e.applyEigenTerm (s := s) a)
          (interpretation a (e.eigenTerm s)))) =
    Candidates.universal
      (Saturated.retype
        (closedAssignment_apply (.ordinary s h) a)
        (interpretation a (closedAssignment (.ordinary s h))))
  let x := interpretation a f
  let moved := Saturated.retype bodyPath x
  calc
    Saturated.retype world
        (Candidates.universal
          (Saturated.retype inner (interpretation a (e.eigenTerm s)))) =
      Saturated.retype world (Candidates.universal moved) :=
        congrArg (fun z => Saturated.retype world (Candidates.universal z))
          innerRewrite
    _ = Candidates.universal
        (Saturated.retype bodyWorld moved) :=
      Saturated.retype_universal (s := s) (a := e.termBody a)
        (b := a) world moved
    _ = Candidates.universal
        (Saturated.retype (bodyPath.trans bodyWorld) x) := by
      congr 1
      exact Saturated.retype_trans bodyPath bodyWorld x
    _ = Candidates.universal
        (Saturated.retype (closedAssignment_apply (.ordinary s h) a) x) := by
      congr 1

/-- A checked universal introduction belongs to the closed universal candidate
    whenever its eigenbody premise belongs to the closed eigenbody candidate. -/
theorem closed_allIntro {G s} (h : History S N [] G) {g : Context S N [] G}
    {a : Formula S N [] (s :: G)}
    (body : Tree .full (.ordinary s h)
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.weakenTerm s g) a)
    (member : (closedCandidate (.ordinary s h) a).predicate body) :
    (closedCandidate h (.all s a)).predicate (.allR body) := by
  rw [closedCandidate_all]
  exact Candidates.universalIntro (closedCandidate (.ordinary s h) a) body member

/-- A transitive universal-term elimination test uses the closed eigenbody
    candidate transported by term instantiation. -/
theorem closed_allTermTest {G s} (h : History S N [] G) {d c}
    {a : Formula S N [] (s :: G)} (t : Term S G s)
    (q : Tree .full h (a.instantiateTerm t :: d) c)
    (test : Candidates.Tests
      (Candidates.universalTermInstance (closedCandidate (.ordinary s h) a) t).predicate q) :
    Candidates.Tests (closedCandidate h (.all s a)).predicate (.allL t q) := by
  rw [closedCandidate_all]
  exact Candidates.universalTermTest (closedCandidate (.ordinary s h) a) t q test

private theorem closedAssignment_restrict_single {G s}
    (h : History S N [] G) (t : Term S G s) :
    (closedAssignment h).restrictTerms (Substitution.single t) =
      (closedAssignment h).term t := by
  apply Assignment.ext
  . intro A v
    change (Logic.HigherOrder.Quantified.composeSubstitution
        (Substitution.single t)
        (Logic.HigherOrder.Quantified.identitySubstitution G)) v =
      (Scoped.History.assign t
        (Logic.HigherOrder.Quantified.identitySubstitution G)) v
    change subst (Logic.HigherOrder.Quantified.identitySubstitution G)
      (Substitution.single t v) =
      (Scoped.History.assign t
        (Logic.HigherOrder.Quantified.identitySubstitution G)) v
    cases v <;> exact substIdentity _
  . intro K i
    cases i

/-- The interpretation at an explicit closed term environment is the same
    as the closed interpretation after term substitution. -/
private theorem closedTermBody {G ty} (h : History S N [] G)
    (a : Formula S N [] (ty :: G)) :
    (closedAssignment h).termBody a = a := by
  let e := closedAssignment h
  calc
    e.termBody a = (e.eigenTerm ty).apply a := (e.applyEigenTerm a).symm
    _ = (closedAssignment (.ordinary ty h)).apply a :=
      congrArg (fun assignment => assignment.apply a)
        (closedAssignment_eigenTerm_eq h)
    _ = a := closedAssignment_apply (.ordinary ty h) a

theorem closedTermInstance {G ty} (h : History S N [] G)
    (a : Formula S N [] (ty :: G)) (t : Term S G ty) :
    Saturated.retype (Assignment.applyTerm (closedAssignment h) a t)
      (interpretation a ((closedAssignment h).term t)) =
      Saturated.retype
        (congrArg (fun body => body.instantiateTerm t)
          (closedTermBody h a).symm)
        (closedCandidate h (a.instantiateTerm t)) := by
  let e := closedAssignment h
  let sigma : Substitution S (ty :: G) G :=
    Logic.HigherOrder.Quantified.instantiateSubstitution ty t
  let inst := a.instantiateTerm t
  let restrictEq := closedAssignment_restrict_single h t
  let restrictCast : (e.restrictTerms sigma).apply a = (e.term t).apply a :=
    congrArg (fun assignment => assignment.apply a) restrictEq
  let subCast : e.apply inst = (e.restrictTerms sigma).apply a :=
    e.applyRestrictTerms sigma a
  let outerCast : e.apply inst = inst := closedAssignment_apply h inst
  let bodyCast : inst = (e.termBody a).instantiateTerm t :=
    congrArg (fun body => body.instantiateTerm t) (closedTermBody h a).symm
  have recursive :
      interpretation inst e =
        Saturated.retype subCast.symm
          (interpretation a (e.restrictTerms sigma)) :=
    interpretation_substitute a sigma e
  change Saturated.retype (Assignment.applyTerm e a t)
      (interpretation a (e.term t)) =
    Saturated.retype bodyCast (Saturated.retype outerCast (interpretation inst e))
  rw [recursive]
  rw [interpretation_congr restrictEq.symm a]
  let x := interpretation a (e.restrictTerms sigma)
  let rightPath : (e.restrictTerms sigma).apply a =
      (e.termBody a).instantiateTerm t :=
    (subCast.symm.trans outerCast).trans bodyCast
  have rightRun :
      Saturated.retype bodyCast
          (Saturated.retype outerCast (Saturated.retype subCast.symm x)) =
        Saturated.retype rightPath x := by
    calc
      Saturated.retype bodyCast
          (Saturated.retype outerCast (Saturated.retype subCast.symm x)) =
        Saturated.retype bodyCast
          (Saturated.retype (subCast.symm.trans outerCast) x) :=
          congrArg (Saturated.retype bodyCast)
            (Saturated.retype_trans subCast.symm outerCast x)
      _ = Saturated.retype rightPath x :=
        Saturated.retype_trans (subCast.symm.trans outerCast) bodyCast x
  calc
    Saturated.retype (Assignment.applyTerm e a t)
        (Saturated.retype restrictCast
          (interpretation a (e.restrictTerms sigma))) =
      Saturated.retype (restrictCast.trans (Assignment.applyTerm e a t))
        (interpretation a (e.restrictTerms sigma)) :=
        Saturated.retype_trans restrictCast (Assignment.applyTerm e a t) _
    _ = Saturated.retype rightPath x :=
      Saturated.retype_proofIrrel _ _ _
    _ = Saturated.retype bodyCast
          (Saturated.retype outerCast (Saturated.retype subCast.symm x)) :=
      rightRun.symm

/-- The closed existential interpretation is the saturated existential over
    the closed interpretations of all term instances. -/
theorem closedCandidate_ex {G ty} (h : History S N [] G)
    (a : Formula S N [] (ty :: G)) :
    closedCandidate h (.ex ty a) =
      Candidates.existential
        (fun t : Term S G ty => closedCandidate h (a.instantiateTerm t)) := by
  let e := closedAssignment h
  let world := closedAssignment_apply h (.ex ty a)
  let bodyWorld : e.termBody a = a := exEqualInjective world
  let family : (t : Term S G ty) -> Saturated h
      (((e.termBody a).instantiateTerm t)) :=
    fun t => Saturated.retype (e.applyTerm a t)
      (interpretation a (e.term t))
  unfold closedCandidate
  rw [interpretation]
  change Saturated.retype world (Candidates.existential family) =
    Candidates.existential
      (fun t : Term S G ty => closedCandidate h (a.instantiateTerm t))
  calc
    Saturated.retype world (Candidates.existential family) =
      Candidates.existential
        (fun t : Term S G ty =>
          Saturated.retype (instantiateTermEqual bodyWorld t) (family t)) :=
      Saturated.retype_existential world family
    _ = Candidates.existential
        (fun t : Term S G ty => closedCandidate h (a.instantiateTerm t)) := by
      congr 1
      funext t
      let bodyCast : a.instantiateTerm t =
          (e.termBody a).instantiateTerm t :=
        congrArg (fun body => body.instantiateTerm t)
          (closedTermBody h a).symm
      have instEq := closedTermInstance h a t
      calc
        Saturated.retype (instantiateTermEqual bodyWorld t) (family t) =
          Saturated.retype (instantiateTermEqual bodyWorld t)
            (Saturated.retype bodyCast
              (closedCandidate h (a.instantiateTerm t))) :=
          congrArg (Saturated.retype (instantiateTermEqual bodyWorld t)) instEq
        _ = Saturated.retype
              (bodyCast.trans (instantiateTermEqual bodyWorld t))
              (closedCandidate h (a.instantiateTerm t)) :=
          Saturated.retype_trans bodyCast
            (instantiateTermEqual bodyWorld t)
            (closedCandidate h (a.instantiateTerm t))
        _ = closedCandidate h (a.instantiateTerm t) :=
          Saturated.retype_proofIrrel _ rfl _

/-- A checked existential introduction belongs to the closed existential
    candidate whenever its chosen instance does. -/
theorem closed_exIntro {G ty} (h : History S N [] G) {g : Context S N [] G}
    {a : Formula S N [] (ty :: G)} (t : Term S G ty)
    (body : Tree .full h g (a.instantiateTerm t))
    (member : (closedCandidate h (a.instantiateTerm t)).predicate body) :
    (closedCandidate h (.ex ty a)).predicate (.exR t body) := by
  rw [closedCandidate_ex]
  exact Candidates.existentialIntro
    (fun witness : Term S G ty => closedCandidate h (a.instantiateTerm witness))
    t body member

/-- Existential-term elimination is a closed-candidate test when the
    continuation is accepted and terminates, and every witness instance tests the corresponding
    closed formula interpretation. -/
theorem closed_exTermTest {G ty} (h : History S N [] G)
    {d : Context S N [] G} {c : Formula S N [] G}
    {a : Formula S N [] (ty :: G)}
    (q : Tree .full (.ordinary ty h)
      (a :: Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.weakenTerm ty d)
      (c.substitute
        (Logic.HigherOrder.Quantified.weakeningSubstitution ty)))
    (checkedRun : Candidates.CheckedTerminating q)
    (instanceTest : forall t : Term S G ty,
      Candidates.Tests (closedCandidate h (a.instantiateTerm t)).predicate
        (q.existentialTermInstance t).tree) :
    Candidates.Tests (closedCandidate h (.ex ty a)).predicate (.exL q) := by
  rw [closedCandidate_ex]
  refine Candidates.existentialTermTest
    (fun witness : Term S G ty => closedCandidate h (a.instantiateTerm witness))
    q { checkedRun := checkedRun, instanceTest := instanceTest }

private theorem closedLiftEmpty {G K}
    (r : Logic.HigherOrder.Nominal.PredicateWorld.Binding.Replacement S N [] [] G) :
    @Logic.HigherOrder.Nominal.PredicateWorld.Binding.Replacement.lift S N [] [] G K r =
      @Logic.HigherOrder.Nominal.PredicateWorld.Binding.Replacement.identity S N [K] G := by
  funext J i
  cases i with
  | here => rfl
  | there j => cases j

private theorem closedPredicateBody_apply {G K}
    (h : History S N [] G) (a : Formula S N [K] G) :
    (closedAssignment h).predicateBody a = a := by
  let e := closedAssignment h
  change (a.substitute
      (Logic.HigherOrder.Quantified.identitySubstitution G)).replace
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Replacement.lift K e.predicates) = a
  rw [Formula.substituteIdentity, closedLiftEmpty e.predicates, Formula.replaceIdentity]

/-- A label together with the maximal terminating candidate at every mapped
    label is an admissible parameter. This shows that an admissible parameter
    need not be determined by the proof-theoretic candidate of a closed
    formula witness. -/
def terminatingParameter {G K} (h : History S N [] G)
    (label : Formula S N [] (K ++ G)) : Parameter h K where
  label := label
  candidateAt l m := Candidates.terminatingCandidate l (m.apply label)
  same equal :=
    terminatingCandidate_retype (equal.apply label)

theorem terminatingParameter_candidate {G K} (h : History S N [] G)
    (label : Formula S N [] (K ++ G)) :
    (terminatingParameter h label).candidate =
      Candidates.terminatingCandidate (History.arguments K h) label := by
  unfold Parameter.candidate terminatingParameter
  exact terminatingCandidate_retype
    (identityFormula (History.arguments K h) label)

/-- The closed interpretation of a predicate binder body. The formal parameter
    is supplied by the existing formal-parameter candidate construction. -/
def closedPredicateBody {G K} (h : History S N [] G)
    (a : Formula S N [K] G) : Saturated (.predicate K h) a :=
  let e := closedAssignment h
  Saturated.retype ((e.formalApply K a).trans
    (closedPredicateBody_apply h a)) (interpretation a (e.formal K))

/-- The closed formula candidate at an arbitrary admissible predicate
    parameter. This keeps the parameter's selected label and candidate family
    explicit; it does not replace a parameter by a syntactic formula witness. -/
def closedPredicateParameter {G K} (h : History S N [] G)
    (a : Formula S N [K] G) (parameter : Parameter h K) :
    Saturated h (a.instantiatePredicate parameter.label) :=
  let e := closedAssignment h
  let bodyEq := exPredEqualInjective (closedAssignment_apply h (.exPred K a))
  Saturated.retype (instantiatePredicateEqual bodyEq parameter.label)
    (Saturated.retype (e.applyPredicate a parameter)
      (interpretation a (e.predicate parameter)))

/-- The closed existential-predicate interpretation is exactly the saturated
    existential over all admissible parameters, with their selected labels. -/
theorem closedCandidate_exPred {G K} (h : History S N [] G)
    (a : Formula S N [K] G) :
    closedCandidate h (.exPred K a) =
      Candidates.existentialPredicate
        (fun parameter : Parameter h K => parameter.label)
        (closedPredicateParameter h a) := by
  let e := closedAssignment h
  let world := closedAssignment_apply h (.exPred K a)
  let family : (parameter : Parameter h K) -> Saturated h
      (((e.predicateBody a).instantiatePredicate parameter.label)) :=
    fun parameter => Saturated.retype (e.applyPredicate a parameter)
      (interpretation a (e.predicate parameter))
  unfold closedCandidate
  rw [interpretation]
  change Saturated.retype world
      (Candidates.existentialPredicate
        (fun parameter : Parameter h K => parameter.label) family) =
    Candidates.existentialPredicate
      (fun parameter : Parameter h K => parameter.label)
      (closedPredicateParameter h a)
  exact Saturated.retype_existentialPredicate world family

/-- The closed universal-predicate interpretation is exactly the saturated
    universal-predicate candidate over `closedPredicateBody`. -/
theorem closedCandidate_allPred {G K} (h : History S N [] G)
    (a : Formula S N [K] G) :
    closedCandidate h (.allPred K a) =
      Candidates.universalPredicate (closedPredicateBody h a) := by
  let e := closedAssignment h
  let world := closedAssignment_apply h (.allPred K a)
  let bodyWorld : e.predicateBody a = a := allPredEqualInjective world
  let inner := e.formalApply K a
  let x := interpretation a (e.formal K)
  unfold closedCandidate
  rw [interpretation]
  change Saturated.retype world
      (Candidates.universalPredicate (Saturated.retype inner x)) =
    Candidates.universalPredicate (closedPredicateBody h a)
  calc
    Saturated.retype world
        (Candidates.universalPredicate (Saturated.retype inner x)) =
      Candidates.universalPredicate
        (Saturated.retype bodyWorld (Saturated.retype inner x)) :=
      Saturated.retype_universalPredicate world (Saturated.retype inner x)
    _ = Candidates.universalPredicate (closedPredicateBody h a) := by
      congr 1
      calc
        Saturated.retype bodyWorld (Saturated.retype inner x) =
          Saturated.retype (inner.trans bodyWorld) x :=
          Saturated.retype_trans inner bodyWorld x
        _ = closedPredicateBody h a :=
          Saturated.retype_proofIrrel (inner.trans bodyWorld)
            ((e.formalApply K a).trans (closedPredicateBody_apply h a)) x

/-- A predicate-universal introduction belongs to the closed candidate when
    its formally opened premise belongs to `closedPredicateBody`. -/
theorem closed_allPredIntro {G K} (h : History S N [] G)
    {g : Context S N [] G} {a : Formula S N [K] G}
    (body : Tree .full (.predicate K h)
      (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.weakenPredicate K g) a)
    (member : (closedPredicateBody h a).predicate body) :
    (closedCandidate h (.allPred K a)).predicate (.allPredR body) := by
  rw [closedCandidate_allPred]
  exact Candidates.universalPredicateIntro (closedPredicateBody h a) body member

/-- A transitive universal-predicate elimination test belongs to the closed
    formula interpretation. -/
theorem closed_allPredTest {G K} (h : History S N [] G) {d c}
    {a : Formula S N [K] G}
    (v : Formula S N [] (K ++ G))
    (q : Tree .full h (a.instantiatePredicate v :: d) c)
    (test : Candidates.Tests
      (Candidates.universalPredicateInstance (closedPredicateBody h a) v).predicate q) :
    Candidates.Tests (closedCandidate h (.allPred K a)).predicate
      (.allPredL v q) := by
  rw [closedCandidate_allPred]
  exact Candidates.universalPredicateTest (closedPredicateBody h a) v q test

private theorem closed_replacementAssignment {G K}
    (h : History S N [] G) (v : Formula S N [] (K ++ G)) :
    (closedAssignment h).predicate
        ((closedAssignment h).replacementParameter v) =
      (closedAssignment h).replacement
        (Logic.HigherOrder.Nominal.PredicateWorld.Binding.Replacement.single v) := by
  apply Assignment.ext
  . intro A x
    rfl
  . intro J i
    cases i with
    | here => rfl
    | there j => cases j

private theorem closed_replacementParameter_label {G K}
    (h : History S N [] G) (v : Formula S N [] (K ++ G)) :
    ((closedAssignment h).replacementParameter v).label = v := by
  change ((closedAssignment h).arguments K).apply v = v
  have arguments : (closedAssignment h).arguments K =
      closedAssignment (History.arguments K h) := by
    apply Assignment.ext
    . intro A v
      change (Logic.HigherOrder.Nominal.PredicateWorld.Binding.underArguments K
        (Logic.HigherOrder.Quantified.identitySubstitution G)) v =
        (Logic.HigherOrder.Quantified.identitySubstitution (K ++ G)) v
      exact congrArg
        (fun substitution => substitution (A := A) v)
        (Logic.HigherOrder.Nominal.PredicateWorld.Binding.underIdentity K G)
    . intro J i
      cases i
  rw [arguments]
  exact closedAssignment_apply (History.arguments K h) v

/-- The canonical parameter generated by a closed formula witness has exactly
    the closed formula candidate after predicate substitution. The equation
    retains the casts for the generated label and predicate-body retyping. -/
theorem closed_replacementCandidate {G K} (h : History S N [] G)
    (a : Formula S N [K] G) (v : Formula S N [] (K ++ G)) :
    let e := closedAssignment h
    let p := e.replacementParameter v
    let bodyEq := closedPredicateBody_apply h a
    let labelEq := closed_replacementParameter_label h v
    Saturated.retype (instantiatePredicateEqual bodyEq p.label)
        (Saturated.retype (e.applyPredicate a p)
          (interpretation a (e.predicate p))) =
      Saturated.retype
        (congrArg (fun value => a.instantiatePredicate value) labelEq.symm)
        (closedCandidate h (a.instantiatePredicate v)) := by
  let e := closedAssignment h
  let p := e.replacementParameter v
  let r : Logic.HigherOrder.Nominal.PredicateWorld.Binding.Replacement S N [K] [] G :=
    Logic.HigherOrder.Nominal.PredicateWorld.Binding.Replacement.single v
  let inst := a.instantiatePredicate v
  let replacementCast : e.apply inst = (e.replacement r).apply a :=
    Assignment.applyReplacement r e a
  let assignmentCast : (e.replacement r).apply a = (e.predicate p).apply a :=
    congrArg (fun assignment => assignment.apply a)
      (closed_replacementAssignment h v).symm
  let directCast : e.apply inst = (e.predicate p).apply a :=
    replacementCast.trans assignmentCast
  let predApplyEq := e.applyPredicate a p
  let bodyEq := closedPredicateBody_apply h a
  let labelEq := closed_replacementParameter_label h v
  let leftCast : (e.predicate p).apply a =
      a.instantiatePredicate p.label :=
    predApplyEq.trans (instantiatePredicateEqual bodyEq p.label)
  let rightCast : (e.predicate p).apply a =
      a.instantiatePredicate p.label :=
    directCast.symm.trans (closedAssignment_apply h inst |>.trans
      (congrArg (fun value => a.instantiatePredicate value) labelEq.symm))
  have recursive : interpretation inst e =
      Saturated.retype directCast.symm (interpretation a (e.predicate p)) := by
    calc
      interpretation inst e =
          Saturated.retype replacementCast.symm
            (interpretation a (e.replacement r)) :=
        interpretation_replace a r e
      _ = Saturated.retype replacementCast.symm
            (Saturated.retype assignmentCast.symm
              (interpretation a (e.predicate p))) :=
        congrArg (Saturated.retype replacementCast.symm)
          (interpretation_congr
            (closed_replacementAssignment h v).symm a)
      _ = Saturated.retype directCast.symm
            (interpretation a (e.predicate p)) :=
        Saturated.retype_trans assignmentCast.symm replacementCast.symm _
  let closedApply := closedAssignment_apply h inst
  let labelCast : inst = a.instantiatePredicate p.label :=
    congrArg (fun value => a.instantiatePredicate value) labelEq.symm
  change Saturated.retype (instantiatePredicateEqual bodyEq p.label)
      (Saturated.retype predApplyEq
        (interpretation a (e.predicate p))) =
    Saturated.retype labelCast
      (Saturated.retype closedApply (interpretation inst e))
  rw [recursive]
  let x := interpretation a (e.predicate p)
  have rightRun :
      Saturated.retype labelCast
          (Saturated.retype closedApply
            (Saturated.retype directCast.symm x)) =
        Saturated.retype rightCast x := by
    calc
      Saturated.retype labelCast
          (Saturated.retype closedApply
            (Saturated.retype directCast.symm x)) =
        Saturated.retype labelCast
          (Saturated.retype (directCast.symm.trans closedApply) x) :=
        congrArg (Saturated.retype labelCast)
          (Saturated.retype_trans directCast.symm closedApply x)
      _ = Saturated.retype rightCast x :=
        Saturated.retype_trans (directCast.symm.trans closedApply) labelCast x
  calc
    Saturated.retype (instantiatePredicateEqual bodyEq p.label)
        (Saturated.retype predApplyEq
          x) =
      Saturated.retype leftCast x :=
        Saturated.retype_trans predApplyEq
          (instantiatePredicateEqual bodyEq p.label) _
    _ = Saturated.retype rightCast x :=
      Saturated.retype_proofIrrel leftCast rightCast _
    _ = Saturated.retype labelCast
          (Saturated.retype closedApply
            (Saturated.retype directCast.symm x)) :=
      rightRun.symm

/-- The public closed candidate at a replacement-generated parameter is the
    closed formula candidate of its witness, after the exact label cast. This
    specializes arbitrary parameters to the generated ones used by an
    existential introduction. -/
theorem closed_replacementParameter_candidate {G K}
    (h : History S N [] G) (a : Formula S N [K] G)
    (v : Formula S N [] (K ++ G)) :
    let p := (closedAssignment h).replacementParameter v
    let labelCast : a.instantiatePredicate v =
        a.instantiatePredicate p.label :=
      congrArg (fun value => a.instantiatePredicate value)
        (closed_replacementParameter_label h v).symm
    closedPredicateParameter h a p =
      Saturated.retype labelCast
        (closedCandidate h (a.instantiatePredicate v)) := by
  let e := closedAssignment h
  let p := e.replacementParameter v
  let labelCast : a.instantiatePredicate v =
      a.instantiatePredicate p.label :=
    congrArg (fun value => a.instantiatePredicate value)
      (closed_replacementParameter_label h v).symm
  let bodyA := exPredEqualInjective (closedAssignment_apply h (.exPred K a))
  let bodyB := closedPredicateBody_apply h a
  let inner := Saturated.retype (e.applyPredicate a p)
    (interpretation a (e.predicate p))
  have canonical : Saturated.retype
      (instantiatePredicateEqual bodyB p.label) inner =
      Saturated.retype labelCast
        (closedCandidate h (a.instantiatePredicate v)) :=
    closed_replacementCandidate h a v
  change Saturated.retype (instantiatePredicateEqual bodyA p.label) inner =
    Saturated.retype labelCast
      (closedCandidate h (a.instantiatePredicate v))
  calc
    Saturated.retype (instantiatePredicateEqual bodyA p.label) inner =
        Saturated.retype (instantiatePredicateEqual bodyB p.label) inner :=
      Saturated.retype_proofIrrel _ _ inner
    _ = Saturated.retype labelCast
          (closedCandidate h (a.instantiatePredicate v)) := canonical

/-- Tests at a replacement-generated parameter correspond exactly to tests
    at its syntactic witness after the label retyping. -/
theorem closed_replacementParameter_test_iff {G K}
    (h : History S N [] G) (a : Formula S N [K] G)
    (v : Formula S N [] (K ++ G)) :
    let p := (closedAssignment h).replacementParameter v
    let labelCast : a.instantiatePredicate v =
        a.instantiatePredicate p.label :=
      congrArg (fun value => a.instantiatePredicate value)
        (closed_replacementParameter_label h v).symm
    forall {d c} (q : Tree .full h
      (a.instantiatePredicate p.label :: d) c),
      Candidates.Tests (closedPredicateParameter h a p).predicate q <->
        Candidates.Tests (closedCandidate h (a.instantiatePredicate v)).predicate
          (q.retype (congrArg (fun formula => formula :: d)
            labelCast.symm) rfl) := by
  intro p labelCast d c q
  have candidate := closed_replacementParameter_candidate h a v
  change closedPredicateParameter h a p =
    Saturated.retype labelCast
      (closedCandidate h (a.instantiatePredicate v)) at candidate
  rw [candidate]
  exact Saturated.retypeTests_iff labelCast
    (closedCandidate h (a.instantiatePredicate v)) q

/-- A formula-witness instance test implies the parameter test at the
    replacement parameter generated by that witness. This covers generated
    parameters only; it does not quantify over other admissible parameters. -/
theorem closed_replacementPredicateTest {G K} (h : History S N [] G)
    {d : Context S N [] G} {c : Formula S N [] G}
    {a : Formula S N [K] G}
    (q : Tree .full (.predicate K h) (a :: weakenPredicate K d)
      (c.rename (fun i => .there i)))
    (accepted : q.check = true)
    (v : Formula S N [] (K ++ G))
    (test : Candidates.Tests
      (closedCandidate h (a.instantiatePredicate v)).predicate
      (q.existentialPredicateInstance v).tree) :
    let p := (closedAssignment h).replacementParameter v
    Candidates.Tests (closedPredicateParameter h a p).predicate
      (q.existentialPredicateInstance p.label).tree := by
  let e := closedAssignment h
  let p := e.replacementParameter v
  let labelEq := closed_replacementParameter_label h v
  let labelCast : a.instantiatePredicate v =
      a.instantiatePredicate p.label :=
    congrArg (fun value => a.instantiatePredicate value) labelEq.symm
  let atLabel := (q.existentialPredicateInstance p.label).tree
  let atWitness := (q.existentialPredicateInstance v).tree
  let back := atLabel.retype
    (congrArg (fun formula => formula :: d) labelCast.symm) rfl
  have agree : back.Agrees atWitness := by
    refine .intro ?_ (.intro ?_ ?_)
    . exact (Tree.retype_check _ _ atLabel).trans
        ((q.existentialPredicateInstance p.label).acceptance accepted)
    . exact (q.existentialPredicateInstance v).acceptance accepted
    . rw [Tree.shape_retype]
      exact (Tree.shape_existentialPredicateInstance q p.label accepted).trans
        (Tree.shape_existentialPredicateInstance q v accepted).symm
  have testAtLabel : Candidates.Tests
      (closedCandidate h (a.instantiatePredicate v)).predicate
      back :=
    ((closedCandidate h (a.instantiatePredicate v)).agreesTests_iff agree).mpr test
  exact (closed_replacementParameter_test_iff h a v
    atLabel).mpr testAtLabel

/-- Every checked existential-predicate introduction with a canonical witness
    belongs to the closed formula interpretation. The proof keeps every label
    and predicate-body cast explicit. -/
theorem closed_exPredIntro {G K} (h : History S N [] G) {g : Context S N [] G}
    {a : Formula S N [K] G} (v : Formula S N [] (K ++ G))
    (body : Tree .full h g (a.instantiatePredicate v))
    (member : (closedCandidate h (a.instantiatePredicate v)).predicate body) :
    (closedCandidate h (.exPred K a)).predicate (.exPredR v body) := by
  let e := closedAssignment h
  let p := e.replacementParameter v
  let x : (parameter : Parameter h K) ->
      Saturated h
        ((e.predicateBody a).instantiatePredicate parameter.label) :=
    fun parameter => Saturated.retype (e.applyPredicate a parameter)
      (interpretation a (e.predicate parameter))
  let bodyEq := closedPredicateBody_apply h a
  let labelEq := closed_replacementParameter_label h v
  let labelCast := congrArg (fun value => a.instantiatePredicate value) labelEq.symm
  let bodyCast := instantiatePredicateEqual bodyEq p.label
  have canonical := closed_replacementCandidate h a v
  change Saturated.retype bodyCast (x p) =
    Saturated.retype labelCast
      (closedCandidate h (a.instantiatePredicate v)) at canonical
  let bodyTarget := body.retype rfl labelCast
  have closedCastMember :
      (Saturated.retype labelCast
        (closedCandidate h (a.instantiatePredicate v))).predicate bodyTarget := by
    apply (Saturated.retypeMember labelCast
      (closedCandidate h (a.instantiatePredicate v)) bodyTarget).mpr
    change (closedCandidate h (a.instantiatePredicate v)).predicate
      (bodyTarget.retype rfl labelCast.symm)
    rw [Tree.retype_retype]
    exact member
  have castMember : (Saturated.retype bodyCast (x p)).predicate bodyTarget := by
    rw [canonical]
    exact closedCastMember
  let sourceBody := body.retype rfl (labelCast.trans bodyCast.symm)
  have sourceMember : (x p).predicate sourceBody := by
    have reflected := (Saturated.retypeMember bodyCast (x p) bodyTarget).mp castMember
    have bodyOk : body.check = true :=
      (closedCandidate h (a.instantiatePredicate v)).membersTerminate body member |>.1
    have agree : sourceBody.Agrees (bodyTarget.retype rfl bodyCast.symm) := by
      refine .intro ?_ (.intro ?_ ?_)
      . simp only [sourceBody, Tree.retype_check, bodyOk]
      . simp only [Tree.retype_check, bodyTarget, Tree.retype_check, bodyOk]
      . simp only [sourceBody, bodyTarget, Tree.shape_retype]
    exact (x p).agrees_iff agree |>.mpr reflected
  let sourceCandidate := Candidates.existentialPredicate
    (value := fun parameter : Parameter h K => parameter.label) x
  have introduced : sourceCandidate.predicate (.exPredR p.label sourceBody) :=
    Candidates.existentialPredicateIntro
      (value := fun parameter : Parameter h K => parameter.label)
      x p sourceBody sourceMember
  let targetTree : Tree .full h g (.exPred K a) := .exPredR v body
  let world := closedAssignment_apply h (.exPred K a)
  have closedMember : (Saturated.retype world sourceCandidate).predicate targetTree := by
    apply (Saturated.retypeMember world sourceCandidate targetTree).mpr
    have bodyOk : body.check = true :=
      (closedCandidate h (a.instantiatePredicate v)).membersTerminate body member |>.1
    have agree :
        (targetTree.retype rfl world.symm).Agrees (.exPredR p.label sourceBody) := by
      have targetCheck : (targetTree.retype rfl world.symm).check = true :=
        (Tree.retype_check rfl world.symm targetTree).trans bodyOk
      have sourceCheck : (Tree.exPredR p.label sourceBody).check = true :=
        (Tree.retype_check rfl (labelCast.trans bodyCast.symm) body).trans bodyOk
      have targetShape : (targetTree.retype rfl world.symm).shape =
          Skeleton.exPredR body.shape := by
        rw [Tree.shape_retype]
        rfl
      have sourceShape : (Tree.exPredR p.label sourceBody).shape =
          Skeleton.exPredR body.shape := by
        change sourceBody.shape.exPredR = body.shape.exPredR
        rw [Tree.shape_retype rfl (labelCast.trans bodyCast.symm) body]
      exact .intro targetCheck (.intro sourceCheck (targetShape.trans sourceShape.symm))
    exact ((sourceCandidate.agrees_iff agree).mpr introduced)
  change (Saturated.retype world
    (interpretation (.exPred K a) e)).predicate targetTree at closedMember
  unfold closedCandidate
  exact closedMember

/-- Existential-predicate elimination is a closed-candidate test when every
    admissible parameter supplies a test at its selected formula. The family
    is explicit: a syntactic witness formula alone does not determine the
    arbitrary candidate stored in a parameter. -/
theorem closed_exPredTest {G K} (h : History S N [] G)
    {d : Context S N [] G} {c : Formula S N [] G}
    {a : Formula S N [K] G}
    (q : Tree .full (.predicate K h) (a :: weakenPredicate K d)
      (c.rename (fun i => .there i)))
    (checkedRun : Candidates.CheckedTerminating q)
    (parameterTest : forall parameter : Parameter h K,
      Candidates.Tests (closedPredicateParameter h a parameter).predicate
        (q.existentialPredicateInstance parameter.label).tree) :
    Candidates.Tests (closedCandidate h (.exPred K a)).predicate (.exPredL q) := by
  rw [closedCandidate_exPred]
  exact Candidates.existentialPredicateFamilyTest
    (fun parameter : Parameter h K => parameter.label)
    (closedPredicateParameter h a) q
    { checkedRun := checkedRun, instanceTest := parameterTest }

/-- It suffices to test the maximal terminating candidate at all syntactic
    witness formulas. The arbitrary candidate carried by a parameter is then
    covered by the universal terminating property. -/
theorem closed_exPredTest_maximal {G K} (h : History S N [] G)
    {d : Context S N [] G} {c : Formula S N [] G}
    {a : Formula S N [K] G}
    (q : Tree .full (.predicate K h) (a :: weakenPredicate K d)
      (c.rename (fun i => .there i)))
    (checkedRun : Candidates.CheckedTerminating q)
    (maximal : forall v : Formula S N [] (K ++ G),
      Candidates.Tests
        (Candidates.terminatingCandidate h (a.instantiatePredicate v)).predicate
        (q.existentialPredicateInstance v).tree) :
    Candidates.Tests (closedCandidate h (.exPred K a)).predicate (.exPredL q) := by
  apply closed_exPredTest h q checkedRun
  intro parameter
  exact Candidates.tests_of_terminatingCandidate
    (x := closedPredicateParameter h a parameter)
    (q.existentialPredicateInstance parameter.label).tree
    (maximal parameter.label)

/-- The remaining premise is explicit: a terminating syntactic-witness
    consumer must terminate when cut with every accepted terminating producer of that
    witness formula. This is the terminating-producer cut-closure obligation, not
    an assumption made by the candidate definitions. -/
theorem closed_exPredTest_of_terminatingCut {G K} (h : History S N [] G)
    {d : Context S N [] G} {c : Formula S N [] G}
    {a : Formula S N [K] G}
    (q : Tree .full (.predicate K h) (a :: weakenPredicate K d)
      (c.rename (fun i => .there i)))
    (checkedRun : Candidates.CheckedTerminating q)
    (cutTerminates : forall (v : Formula S N [] (K ++ G)),
      forall {g} (p : Tree .full h g (a.instantiatePredicate v)),
        Candidates.CheckedTerminating p ->
        Terminates (.cut p (q.existentialPredicateInstance v).tree)) :
    Candidates.Tests (closedCandidate h (.exPred K a)).predicate (.exPredL q) := by
  apply closed_exPredTest_maximal h q checkedRun
  intro v
  refine .intro (Tree.existentialPredicateInstanceTerminates q v checkedRun) ?_
  intro g p runP
  exact cutTerminates v p runP

end Interpretation
end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
