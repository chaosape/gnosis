import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.InterpretationSubstitution

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Interpretation

open Logic.HigherOrder.Nominal.PredicateWorld.Binding
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Candidates

variable {S : Signature} {N : List (Ty S.arity)}

namespace Assignment

variable {P Q R G H J} {k : History S N Q H} {l : History S N R J}

theorem restrictPredicatesTransport (rho : Renaming P R)
    (e : Assignment k R G) (m : WorldMap k l) :
    (e.transport m).restrictPredicates rho =
      (e.restrictPredicates rho).transport m := by
  apply ext
  . intro A v
    rfl
  . intro K i
    rfl

theorem restrictPredicatesEigenTerm {s} (rho : Renaming P R)
    (e : Assignment k R G) :
    (e.eigenTerm s).restrictPredicates rho =
      (e.restrictPredicates rho).eigenTerm s := by
  apply ext
  . intro A v
    rfl
  . intro K i
    rfl

theorem restrictPredicatesFormal {K} (rho : Renaming P R)
    (e : Assignment k R G) :
    (e.formal K).restrictPredicates (liftRenaming K rho) =
      (e.restrictPredicates rho).formal K := by
  unfold formal
  apply ext
  . intro A v
    rfl
  . intro J i
    cases i with
    | here => rfl
    | there j => rfl

end Assignment

theorem interpretation_rename {P G R Q H} {k : History S N Q H}
    (a : Formula S N P G) (rho : Renaming P R) (e : Assignment k R G) :
    interpretation (a.rename rho) e =
      Saturated.retype (Assignment.applyRestrictPredicates rho e a).symm
        (interpretation a (e.restrictPredicates rho)) := by
  induction a generalizing R Q H with
  | fixed f =>
    simp only [Formula.rename, interpretation_fixed]
    rfl
  | pred i args =>
    simp only [Formula.rename]
    rw [interpretation_pred, interpretation_pred]
    rfl
  | tensor a b iha ihb =>
    change interpretation (.tensor (a.rename rho) (b.rename rho)) e =
      Saturated.retype (Assignment.applyRestrictPredicates rho e (.tensor a b)).symm
        (interpretation (.tensor a b) (e.restrictPredicates rho))
    rw [interpretation_tensor, interpretation_tensor]
    let one := (Assignment.applyRestrictPredicates rho e a).symm
    let two := (Assignment.applyRestrictPredicates rho e b).symm
    change Candidates.tensor (interpretation (a.rename rho) e)
        (interpretation (b.rename rho) e) =
      Saturated.retype (pairCongr Formula.tensor one two)
        (Candidates.tensor (interpretation a (e.restrictPredicates rho))
          (interpretation b (e.restrictPredicates rho)))
    rw [Saturated.retype_tensor]
    rw [iha rho e, ihb rho e]
  | lolli a b iha ihb =>
    change interpretation (.lolli (a.rename rho) (b.rename rho)) e =
      Saturated.retype (Assignment.applyRestrictPredicates rho e (.lolli a b)).symm
        (interpretation (.lolli a b) (e.restrictPredicates rho))
    rw [interpretation_lolli, interpretation_lolli]
    let one := (Assignment.applyRestrictPredicates rho e a).symm
    let two := (Assignment.applyRestrictPredicates rho e b).symm
    change Candidates.implication (interpretation (a.rename rho) e)
        (interpretation (b.rename rho) e) =
      Saturated.retype (pairCongr Formula.lolli one two)
        (Candidates.implication (interpretation a (e.restrictPredicates rho))
          (interpretation b (e.restrictPredicates rho)))
    rw [Saturated.retype_lolli]
    rw [iha rho e, ihb rho e]
  | conj a b iha ihb =>
    change interpretation (.conj (a.rename rho) (b.rename rho)) e =
      Saturated.retype (Assignment.applyRestrictPredicates rho e (.conj a b)).symm
        (interpretation (.conj a b) (e.restrictPredicates rho))
    rw [interpretation_conj, interpretation_conj]
    let one := (Assignment.applyRestrictPredicates rho e a).symm
    let two := (Assignment.applyRestrictPredicates rho e b).symm
    change Candidates.conjunction (interpretation (a.rename rho) e)
        (interpretation (b.rename rho) e) =
      Saturated.retype (pairCongr Formula.conj one two)
        (Candidates.conjunction (interpretation a (e.restrictPredicates rho))
          (interpretation b (e.restrictPredicates rho)))
    rw [Saturated.retype_conj]
    rw [iha rho e, ihb rho e]
  | plus a b iha ihb =>
    change interpretation (.plus (a.rename rho) (b.rename rho)) e =
      Saturated.retype (Assignment.applyRestrictPredicates rho e (.plus a b)).symm
        (interpretation (.plus a b) (e.restrictPredicates rho))
    rw [interpretation_plus, interpretation_plus]
    let one := (Assignment.applyRestrictPredicates rho e a).symm
    let two := (Assignment.applyRestrictPredicates rho e b).symm
    change Candidates.disjunction (interpretation (a.rename rho) e)
        (interpretation (b.rename rho) e) =
      Saturated.retype (pairCongr Formula.plus one two)
        (Candidates.disjunction (interpretation a (e.restrictPredicates rho))
          (interpretation b (e.restrictPredicates rho)))
    rw [Saturated.retype_plus]
    rw [iha rho e, ihb rho e]
  | bang a iha =>
    change interpretation (.bang (a.rename rho)) e =
      Saturated.retype (Assignment.applyRestrictPredicates rho e (.bang a)).symm
        (interpretation (.bang a) (e.restrictPredicates rho))
    rw [interpretation_bang, interpretation_bang]
    let one := (Assignment.applyRestrictPredicates rho e a).symm
    change Candidates.exponential (interpretation (a.rename rho) e) =
      Saturated.retype (congrArg Formula.bang one)
        (Candidates.exponential (interpretation a (e.restrictPredicates rho)))
    rw [Saturated.retype_bang, iha rho e]
  | all s a iha =>
    change interpretation (.all s (a.rename rho)) e =
      Saturated.retype (Assignment.applyRestrictPredicates rho e (.all s a)).symm
        (interpretation (.all s a) (e.restrictPredicates rho))
    rw [interpretation_all, interpretation_all]
    have bodyEq : (e.restrictPredicates rho).termBody a =
        e.termBody (a.rename rho) := by
      unfold Assignment.termBody
      rw [Formula.renameSubstitute, Formula.renameReplace]
      rfl
    have outerAll : Formula.all s ((e.restrictPredicates rho).termBody a) =
        Formula.all s (e.termBody (a.rename rho)) := by
      change (e.restrictPredicates rho).apply (Formula.all s a) =
        e.apply ((Formula.all s a).rename rho)
      exact (Assignment.applyRestrictPredicates rho e (.all s a)).symm
    change Candidates.universal
        (Saturated.retype (e.applyEigenTerm (s := s) (a.rename rho))
          (interpretation (a.rename rho) (e.eigenTerm s))) =
      Saturated.retype outerAll
        (Candidates.universal
          (Saturated.retype ((e.restrictPredicates rho).applyEigenTerm (s := s) a)
            (interpretation a ((e.restrictPredicates rho).eigenTerm s))))
    rw [Saturated.retype_universal outerAll]
    apply congrArg Candidates.universal
    rw [show allEqualInjective outerAll = bodyEq from Subsingleton.elim _ _]
    let castSub := (Assignment.applyRestrictPredicates rho (e.eigenTerm s) a).symm
    let castLeft := e.applyEigenTerm (s := s) (a.rename rho)
    let castRight := (e.restrictPredicates rho).applyEigenTerm (s := s) a
    let sameAssignment := Assignment.restrictPredicatesEigenTerm (s := s) rho e
    let castAssignment : ((e.restrictPredicates rho).eigenTerm s).apply a =
        ((e.eigenTerm s).restrictPredicates rho).apply a :=
      congrArg (fun g => g.apply a) sameAssignment.symm
    have recursive := iha rho (e.eigenTerm s)
    calc
      Saturated.retype castLeft
          (interpretation (a.rename rho) (e.eigenTerm s)) =
          Saturated.retype castLeft
            (Saturated.retype castSub
              (interpretation a ((e.eigenTerm s).restrictPredicates rho))) := by
          rw [recursive]
      _ = Saturated.retype (castSub.trans castLeft)
            (interpretation a ((e.eigenTerm s).restrictPredicates rho)) :=
          Saturated.retype_trans castSub castLeft _
      _ = Saturated.retype (castSub.trans castLeft)
            (Saturated.retype castAssignment
              (interpretation a ((e.restrictPredicates rho).eigenTerm s))) := by
          exact congrArg (Saturated.retype (castSub.trans castLeft))
            (interpretation_congr sameAssignment a)
      _ = Saturated.retype (castAssignment.trans (castSub.trans castLeft))
            (interpretation a ((e.restrictPredicates rho).eigenTerm s)) :=
          Saturated.retype_trans castAssignment (castSub.trans castLeft) _
      _ = Saturated.retype (castRight.trans bodyEq)
            (interpretation a ((e.restrictPredicates rho).eigenTerm s)) :=
          Saturated.retype_proofIrrel _ _ _
      _ = Saturated.retype bodyEq
            (Saturated.retype castRight
              (interpretation a ((e.restrictPredicates rho).eigenTerm s))) :=
          (Saturated.retype_trans castRight bodyEq _).symm
  | ex s a iha =>
    change interpretation (.ex s (a.rename rho)) e =
      Saturated.retype (Assignment.applyRestrictPredicates rho e (.ex s a)).symm
        (interpretation (.ex s a) (e.restrictPredicates rho))
    rw [interpretation_ex, interpretation_ex]
    have bodyEq : (e.restrictPredicates rho).termBody a =
        e.termBody (a.rename rho) := by
      unfold Assignment.termBody
      rw [Formula.renameSubstitute, Formula.renameReplace]
      rfl
    have outerEx : Formula.ex s ((e.restrictPredicates rho).termBody a) =
        Formula.ex s (e.termBody (a.rename rho)) := by
      change (e.restrictPredicates rho).apply (Formula.ex s a) =
        e.apply ((Formula.ex s a).rename rho)
      exact (Assignment.applyRestrictPredicates rho e (.ex s a)).symm
    change Candidates.existential (fun t =>
        Saturated.retype (e.applyTerm (s := s) (a.rename rho) t)
          (interpretation (a.rename rho) (e.term t))) =
      Saturated.retype outerEx
        (Candidates.existential fun t =>
          Saturated.retype ((e.restrictPredicates rho).applyTerm (s := s) a t)
            (interpretation a ((e.restrictPredicates rho).term t)))
    rw [Saturated.retype_existential outerEx]
    apply congrArg Candidates.existential
    funext t
    let castSub := (Assignment.applyRestrictPredicates rho (e.term t) a).symm
    let castLeft := e.applyTerm (s := s) (a.rename rho) t
    let castRight := (e.restrictPredicates rho).applyTerm (s := s) a t
    let sameAssignment := Assignment.restrictPredicatesTerm (s := s) rho e t
    let castAssignment : ((e.restrictPredicates rho).term t).apply a =
        ((e.term t).restrictPredicates rho).apply a :=
      congrArg (fun g => g.apply a) sameAssignment.symm
    have recursive := iha rho (e.term t)
    calc
      Saturated.retype castLeft
          (interpretation (a.rename rho) (e.term t)) =
          Saturated.retype castLeft
            (Saturated.retype castSub
              (interpretation a ((e.term t).restrictPredicates rho))) := by
          rw [recursive]
      _ = Saturated.retype (castSub.trans castLeft)
            (interpretation a ((e.term t).restrictPredicates rho)) :=
          Saturated.retype_trans castSub castLeft _
      _ = Saturated.retype (castSub.trans castLeft)
            (Saturated.retype castAssignment
              (interpretation a ((e.restrictPredicates rho).term t))) := by
          exact congrArg (Saturated.retype (castSub.trans castLeft))
            (interpretation_congr sameAssignment a)
      _ = Saturated.retype (castAssignment.trans (castSub.trans castLeft))
            (interpretation a ((e.restrictPredicates rho).term t)) :=
          Saturated.retype_trans castAssignment (castSub.trans castLeft) _
      _ = Saturated.retype
            (castRight.trans (instantiateTermEqual (exEqualInjective outerEx) t))
            (interpretation a ((e.restrictPredicates rho).term t)) :=
          Saturated.retype_proofIrrel _ _ _
      _ = Saturated.retype
            (instantiateTermEqual (exEqualInjective outerEx) t)
            (Saturated.retype castRight
              (interpretation a ((e.restrictPredicates rho).term t))) :=
          (Saturated.retype_trans castRight
            (instantiateTermEqual (exEqualInjective outerEx) t) _).symm
  | nabla s allowed a iha =>
    change interpretation (.nabla s allowed (a.rename rho)) e =
      Saturated.retype (Assignment.applyRestrictPredicates rho e (.nabla s allowed a)).symm
        (interpretation (.nabla s allowed a) (e.restrictPredicates rho))
    rw [interpretation_nabla, interpretation_nabla]
    have bodyEq : ((e.restrictPredicates rho).fresh s allowed).apply a =
        (e.fresh s allowed).apply (a.rename rho) := by
      have raw := Assignment.applyRestrictPredicates rho (e.fresh s allowed) a
      have transport := congrArg (fun g => g.apply a)
        (Assignment.restrictPredicatesFresh allowed rho e)
      exact (raw.trans transport).symm
    let subCast := (e.applyNabla (s := s) allowed (a.rename rho)).symm
    let innerCast := ((e.restrictPredicates rho).applyNabla
      (s := s) allowed a).symm
    let outerCast := (Assignment.applyRestrictPredicates rho e
      (.nabla s allowed a)).symm
    rw [Saturated.retype_trans innerCast outerCast]
    let bridge : e.apply ((Formula.nabla s allowed a).rename rho) =
        e.apply (Formula.nabla s allowed (a.rename rho)) := rfl
    let jfull : Formula.nabla s allowed
          (((e.restrictPredicates rho).fresh s allowed).apply a) =
        e.apply (Formula.nabla s allowed (a.rename rho)) :=
      innerCast.trans (outerCast.trans bridge)
    rw [show innerCast.trans outerCast = jfull from Subsingleton.elim _ _]
    change Saturated.retype subCast
        (Candidates.block (interpretation (a.rename rho) (e.fresh s allowed))) =
      Saturated.retype jfull
        (Candidates.block (interpretation a ((e.restrictPredicates rho).fresh s allowed)))
    let jNabla := jfull.trans subCast.symm
    have expand := Saturated.retype_trans jNabla subCast
      (Candidates.block (interpretation a ((e.restrictPredicates rho).fresh s allowed)))
    rw [show jNabla.trans subCast = jfull from Subsingleton.elim _ _] at expand
    rw [<- expand]
    apply congrArg (Saturated.retype subCast)
    let outerNabla := congrArg (Formula.nabla s allowed) bodyEq
    rw [show jNabla = outerNabla from Subsingleton.elim _ _]
    rw [Saturated.retype_nabla bodyEq]
    apply congrArg Candidates.block
    let castSub := (Assignment.applyRestrictPredicates rho
      (e.fresh s allowed) a).symm
    let sameAssignment := Assignment.restrictPredicatesFresh allowed rho e
    let castAssignment : ((e.restrictPredicates rho).fresh s allowed).apply a =
        ((e.fresh s allowed).restrictPredicates rho).apply a :=
      congrArg (fun g => g.apply a)
        sameAssignment.symm
    have recursive := iha rho (e.fresh s allowed)
    calc
      interpretation (a.rename rho) (e.fresh s allowed) =
          Saturated.retype castSub
            (interpretation a ((e.fresh s allowed).restrictPredicates rho)) := recursive
      _ = Saturated.retype castSub
            (Saturated.retype castAssignment
              (interpretation a ((e.restrictPredicates rho).fresh s allowed))) := by
          exact congrArg (Saturated.retype castSub)
            (interpretation_congr sameAssignment a)
      _ = Saturated.retype (castAssignment.trans castSub)
            (interpretation a ((e.restrictPredicates rho).fresh s allowed)) :=
          Saturated.retype_trans castAssignment castSub _
      _ = Saturated.retype bodyEq
            (interpretation a ((e.restrictPredicates rho).fresh s allowed)) :=
          Saturated.retype_proofIrrel _ _ _
  | allPred K a iha =>
    rename_i P0 G0
    change interpretation (.allPred K (a.rename (liftRenaming K rho))) e =
      Saturated.retype (Assignment.applyRestrictPredicates rho e (.allPred K a)).symm
        (interpretation (.allPred K a) (e.restrictPredicates rho))
    rw [interpretation_allPred, interpretation_allPred]
    have bodyEq : (e.restrictPredicates rho).predicateBody a =
        e.predicateBody (a.rename (liftRenaming K rho)) := by
      unfold Assignment.predicateBody
      rw [Formula.renameSubstitute, Formula.renameReplace]
      have predicates :
          @Eq (Replacement S N (K :: P0) (K :: Q) H)
            (Replacement.precompose (liftRenaming K rho) (Replacement.lift K e.predicates))
            (Replacement.lift K (e.restrictPredicates rho).predicates) := by
        apply Assignment.replacementExt
        intro J i
        cases i <;> rfl
      rw [predicates]
      rfl
    have outerAllPred : Formula.allPred K ((e.restrictPredicates rho).predicateBody a) =
        Formula.allPred K (e.predicateBody (a.rename (liftRenaming K rho))) := by
      change (e.restrictPredicates rho).apply (Formula.allPred K a) =
        e.apply ((Formula.allPred K a).rename rho)
      exact (Assignment.applyRestrictPredicates rho e (.allPred K a)).symm
    change Candidates.universalPredicate
        (Saturated.retype (e.formalApply K (a.rename (liftRenaming K rho)))
          (interpretation (a.rename (liftRenaming K rho)) (e.formal K))) =
      Saturated.retype outerAllPred
        (Candidates.universalPredicate
          (Saturated.retype ((e.restrictPredicates rho).formalApply K a)
            (interpretation a ((e.restrictPredicates rho).formal K))))
    rw [Saturated.retype_universalPredicate outerAllPred]
    apply congrArg Candidates.universalPredicate
    rw [show allPredEqualInjective outerAllPred = bodyEq from Subsingleton.elim _ _]
    let castSub := (Assignment.applyRestrictPredicates (liftRenaming K rho)
      (e.formal K) a).symm
    let castLeft := e.formalApply K (a.rename (liftRenaming K rho))
    let castRight := (e.restrictPredicates rho).formalApply K a
    let sameAssignment := Assignment.restrictPredicatesFormal (K := K) rho e
    let castAssignment : ((e.restrictPredicates rho).formal K).apply a =
        ((e.formal K).restrictPredicates (liftRenaming K rho)).apply a :=
      congrArg (fun g => g.apply a) sameAssignment.symm
    have recursive := iha (liftRenaming K rho) (e.formal K)
    calc
      Saturated.retype castLeft
          (interpretation (a.rename (liftRenaming K rho)) (e.formal K)) =
          Saturated.retype castLeft
            (Saturated.retype castSub
              (interpretation a ((e.formal K).restrictPredicates
                (liftRenaming K rho)))) := by
          rw [recursive]
      _ = Saturated.retype (castSub.trans castLeft)
            (interpretation a ((e.formal K).restrictPredicates
              (liftRenaming K rho))) :=
          Saturated.retype_trans castSub castLeft _
      _ = Saturated.retype (castSub.trans castLeft)
            (Saturated.retype castAssignment
              (interpretation a ((e.restrictPredicates rho).formal K))) := by
          exact congrArg (Saturated.retype (castSub.trans castLeft))
            (interpretation_congr sameAssignment a)
      _ = Saturated.retype (castAssignment.trans (castSub.trans castLeft))
            (interpretation a ((e.restrictPredicates rho).formal K)) :=
          Saturated.retype_trans castAssignment (castSub.trans castLeft) _
      _ = Saturated.retype (castRight.trans bodyEq)
            (interpretation a ((e.restrictPredicates rho).formal K)) :=
          Saturated.retype_proofIrrel _ _ _
      _ = Saturated.retype bodyEq
            (Saturated.retype castRight
              (interpretation a ((e.restrictPredicates rho).formal K))) :=
          (Saturated.retype_trans castRight bodyEq _).symm
  | exPred K a iha =>
    rename_i P0 G0
    change interpretation (.exPred K (a.rename (liftRenaming K rho))) e =
      Saturated.retype (Assignment.applyRestrictPredicates rho e (.exPred K a)).symm
        (interpretation (.exPred K a) (e.restrictPredicates rho))
    rw [interpretation_exPred, interpretation_exPred]
    have bodyEq : (e.restrictPredicates rho).predicateBody a =
        e.predicateBody (a.rename (liftRenaming K rho)) := by
      unfold Assignment.predicateBody
      rw [Formula.renameSubstitute, Formula.renameReplace]
      have predicates :
          @Eq (Replacement S N (K :: P0) (K :: Q) H)
            (Replacement.precompose (liftRenaming K rho) (Replacement.lift K e.predicates))
            (Replacement.lift K (e.restrictPredicates rho).predicates) := by
        apply Assignment.replacementExt
        intro J i
        cases i <;> rfl
      rw [predicates]
      rfl
    have outerExPred : Formula.exPred K ((e.restrictPredicates rho).predicateBody a) =
        Formula.exPred K (e.predicateBody (a.rename (liftRenaming K rho))) := by
      change (e.restrictPredicates rho).apply (Formula.exPred K a) =
        e.apply ((Formula.exPred K a).rename rho)
      exact (Assignment.applyRestrictPredicates rho e (.exPred K a)).symm
    change Candidates.existentialPredicate (fun p : Parameter _ K => p.label)
        (fun p => Saturated.retype
          (e.applyPredicate (a.rename (liftRenaming K rho)) p)
          (interpretation (a.rename (liftRenaming K rho)) (e.predicate p))) =
      Saturated.retype outerExPred
        (Candidates.existentialPredicate (fun p : Parameter _ K => p.label)
          (fun p => Saturated.retype
            ((e.restrictPredicates rho).applyPredicate a p)
            (interpretation a ((e.restrictPredicates rho).predicate p))))
    rw [Saturated.retype_existentialPredicate outerExPred]
    apply congrArg (Candidates.existentialPredicate
      (fun p : Parameter _ K => p.label))
    funext p
    let castSub := (Assignment.applyRestrictPredicates (liftRenaming K rho)
      (e.predicate p) a).symm
    let castLeft := e.applyPredicate (a.rename (liftRenaming K rho)) p
    let castRight := (e.restrictPredicates rho).applyPredicate a p
    let sameAssignment := Assignment.restrictPredicatesPredicate rho e p
    let castAssignment : ((e.restrictPredicates rho).predicate p).apply a =
        ((e.predicate p).restrictPredicates (liftRenaming K rho)).apply a :=
      congrArg (fun g => g.apply a) sameAssignment.symm
    have recursive := iha (liftRenaming K rho) (e.predicate p)
    calc
      Saturated.retype castLeft
          (interpretation (a.rename (liftRenaming K rho)) (e.predicate p)) =
          Saturated.retype castLeft
            (Saturated.retype castSub
              (interpretation a ((e.predicate p).restrictPredicates
                (liftRenaming K rho)))) := by
          rw [recursive]
      _ = Saturated.retype (castSub.trans castLeft)
            (interpretation a ((e.predicate p).restrictPredicates
              (liftRenaming K rho))) :=
          Saturated.retype_trans castSub castLeft _
      _ = Saturated.retype (castSub.trans castLeft)
            (Saturated.retype castAssignment
              (interpretation a ((e.restrictPredicates rho).predicate p))) := by
          exact congrArg (Saturated.retype (castSub.trans castLeft))
            (interpretation_congr sameAssignment a)
      _ = Saturated.retype (castAssignment.trans (castSub.trans castLeft))
            (interpretation a ((e.restrictPredicates rho).predicate p)) :=
          Saturated.retype_trans castAssignment (castSub.trans castLeft) _
      _ = Saturated.retype
            (castRight.trans
              (instantiatePredicateEqual (exPredEqualInjective outerExPred) p.label))
            (interpretation a ((e.restrictPredicates rho).predicate p)) :=
          Saturated.retype_proofIrrel _ _ _
      _ = Saturated.retype
            (instantiatePredicateEqual (exPredEqualInjective outerExPred) p.label)
            (Saturated.retype castRight
              (interpretation a ((e.restrictPredicates rho).predicate p))) :=
          (Saturated.retype_trans castRight
            (instantiatePredicateEqual (exPredEqualInjective outerExPred) p.label) _).symm

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Interpretation
