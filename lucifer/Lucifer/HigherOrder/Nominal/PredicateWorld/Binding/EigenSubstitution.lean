import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.ReplacementComposition

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution liftSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

def History.arguments (K : List (Ty S.arity)) {P G} (h : History S N P G) : History S N P (K ++ G) :=
  match K with | [] => h | s :: K => .ordinary s (History.arguments K h)

def WorldMap.liftArguments (K : List (Ty S.arity)) {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) : WorldMap (History.arguments K h) (History.arguments K k) :=
  match K with | [] => m | s :: K => .liftOrdinary s (m.liftArguments K)

theorem WorldMap.liftArgumentsTerms {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (K : List (Ty S.arity)) :
    @Eq (Substitution S (K ++ G) (K ++ H)) (m.liftArguments K).terms (underArguments K m.terms) := by
  induction K with
  | nil => rfl
  | cons s K ih =>
    change @Eq (Substitution S (s :: K ++ G) (s :: K ++ H))
      (Substitution.lift s (m.liftArguments K).terms) (Substitution.lift s (underArguments K m.terms))
    rw [ih]

theorem WorldMap.liftArgumentsPredicates {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (K : List (Ty S.arity)) :
    @Eq (Replacement S N P Q (K ++ H)) (m.liftArguments K).predicates (Replacement.mapTerms m.predicates (captureArguments K H)) := by
  induction K with
  | nil => exact (Replacement.mapTermsIdentity m.predicates).symm
  | cons s K ih =>
    change @Eq (Replacement S N P Q (s :: K ++ H)) (Replacement.mapTerms (m.liftArguments K).predicates (weakeningSubstitution s)) _
    rw [ih, Replacement.mapTermsComposition]
    rfl

theorem WorldMap.applyLiftOrdinary {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (s : Ty S.arity) (a : Formula S N P G) :
    (WorldMap.liftOrdinary s m).apply (a.substitute (weakeningSubstitution s)) = (m.apply a).substitute (weakeningSubstitution s) := by
  change ((a.substitute (weakeningSubstitution s)).substitute (liftSubstitution s m.terms)).replace
    (Replacement.mapTerms m.predicates (weakeningSubstitution s)) = _
  rw [Formula.substituteComposition, weakenLift, <- Formula.substituteComposition, <- Formula.replaceSubstitute]
  rfl

theorem WorldMap.applyLiftFresh {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (s : Ty S.arity) (allowed : List.Mem s N) (a : Formula S N P G) :
    (WorldMap.liftFresh s allowed m).apply (a.substitute (weakeningSubstitution s)) = (m.apply a).substitute (weakeningSubstitution s) :=
  m.applyLiftOrdinary s a

theorem WorldMap.applyLiftPredicate {P Q G H} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (K : List (Ty S.arity)) (a : Formula S N P G) :
    (WorldMap.liftPredicate K m).apply (a.rename (fun i => .there i)) = (m.apply a).rename (fun i => .there i) := by
  change ((a.rename (fun i => .there i)).substitute m.terms).replace (Replacement.lift K m.predicates) = _
  rw [Formula.renameSubstitute, Formula.renameReplace]
  exact ((a.substitute m.terms).replaceRename m.predicates (fun i => .there i)).symm

/-- Instantiating a predicate before world substitution is literally the
    same as substituting its body and closure in their respective lifted
    worlds, then instantiating. This is the substitution square needed for
    the future principal predicate-quantifier cut cases. -/
theorem WorldMap.applyInstantiatePredicate {P Q G H K} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (a : Formula S N (K :: P) G) (value : Formula S N P (K ++ G)) :
    m.apply (a.instantiatePredicate value) =
      ((WorldMap.liftPredicate K m).apply a).instantiatePredicate ((m.liftArguments K).apply value) := by
  change ((a.replace (Replacement.single value)).substitute m.terms).replace m.predicates =
    ((a.substitute m.terms).replace (Replacement.lift K m.predicates)).replace
      (Replacement.single ((value.substitute (m.liftArguments K).terms).replace (m.liftArguments K).predicates))
  rw [Formula.replaceSubstitute, Formula.replaceComposition, Formula.replaceComposition,
    <- Replacement.composeBind, Replacement.composeSingle, Replacement.bindLiftSingle,
    m.liftArgumentsTerms, m.liftArgumentsPredicates]

theorem WorldMap.applyAllPredicate {P Q G H K} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (a : Formula S N (K :: P) G) :
    m.apply (.allPred K a) = .allPred K ((WorldMap.liftPredicate K m).apply a) := rfl

theorem WorldMap.applyExistsPredicate {P Q G H K} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (a : Formula S N (K :: P) G) :
    m.apply (.exPred K a) = .exPred K ((WorldMap.liftPredicate K m).apply a) := rfl

/-- Opening a predicate closure commutes with world substitution. The
    world map is lifted across the formal arguments, not their values. -/
theorem WorldMap.applyOpenArguments {P Q G H K} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (a : Formula S N P (K ++ G)) (args : Substitution S K G) :
    m.apply (a.openArguments args) =
      ((m.liftArguments K).apply a).openArguments (composeSubstitution args m.terms) := by
  unfold WorldMap.apply
  rw [Formula.openSubstitution, Formula.openReplace, m.liftArgumentsTerms, m.liftArgumentsPredicates]

/-- Term instantiation removes an ordinary binder. It is not a license to
    replace a fresh declaration by an arbitrary term. -/
def Formula.instantiateTerm {P G s} (a : Formula S N P (s :: G)) (t : Term S G s) : Formula S N P G :=
  a.substitute (Substitution.single t)

theorem weakenSingle {G s} (t : Term S G s) :
    @Eq (Substitution S G G) (composeSubstitution (weakeningSubstitution s) (Substitution.single t))
      (identitySubstitution G) := rfl

theorem Formula.instantiateTermWeaken {P G s} (a : Formula S N P G) (t : Term S G s) :
    (a.substitute (weakeningSubstitution s)).instantiateTerm t = a := by
  rw [instantiateTerm, substituteComposition, weakenSingle, substituteIdentity]

theorem Formula.instantiatePredicateWeaken {P G K} (a : Formula S N P G) (value : Formula S N P (K ++ G)) :
    (a.rename (fun i => .there i)).instantiatePredicate value = a := by
  rw [instantiatePredicate, renameReplace]
  exact a.replaceIdentity

theorem WorldMap.applyInstantiateTerm {P Q G H s} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (a : Formula S N P (s :: G)) (t : Term S G s) :
    m.apply (a.instantiateTerm t) =
      ((WorldMap.liftOrdinary s m).apply a).instantiateTerm (subst m.terms t) := by
  change ((a.substitute (Substitution.single t)).substitute m.terms).replace m.predicates =
    (((a.substitute (liftSubstitution s m.terms)).replace
      (Replacement.mapTerms m.predicates (weakeningSubstitution s))).substitute (Substitution.single (subst m.terms t)))
  rw [Formula.replaceSubstitute, Formula.substituteComposition, Formula.substituteComposition,
    Replacement.mapTermsComposition, weakenSingle, Replacement.mapTermsIdentity,
    Scoped.substitutionInstantiateComposition]

theorem WorldMap.applyAllTerm {P Q G H s} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (a : Formula S N P (s :: G)) :
    m.apply (.all s a) = .all s ((WorldMap.liftOrdinary s m).apply a) := rfl

theorem WorldMap.applyExistsTerm {P Q G H s} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (a : Formula S N P (s :: G)) :
    m.apply (.ex s a) = .ex s ((WorldMap.liftOrdinary s m).apply a) := rfl

theorem WorldMap.applyNabla {P Q G H s} {h : History S N P G} {k : History S N Q H}
    (m : WorldMap h k) (allowed : List.Mem s N) (a : Formula S N P (s :: G)) :
    m.apply (.nabla s allowed a) = .nabla s allowed ((WorldMap.liftFresh s allowed m).apply a) := rfl

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
