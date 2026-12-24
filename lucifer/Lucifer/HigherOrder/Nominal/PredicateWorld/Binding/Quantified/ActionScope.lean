import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.ActionLaws

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

def Action.liftArguments {P Q G H} {h : History S N P G} {k : History S N Q H}
    (K : List (Ty S.arity)) (m : Action h k) : Action (Binding.History.arguments K h) (Binding.History.arguments K k) where
  terms := underArguments K m.terms
  predicates := Replacement.mapTerms m.predicates (captureArguments K H)
  represented := by
    let .intro w (.intro ht hp) := m.represented
    refine .intro (w.liftArguments K) ?_
    rw [WorldMap.liftArgumentsTerms, WorldMap.liftArgumentsPredicates, ht, hp]
    exact .intro rfl rfl

def Action.liftPredicate {P Q G H} {h : History S N P G} {k : History S N Q H}
    (K : List (Ty S.arity)) (m : Action h k) : Action (.predicate K h) (.predicate K k) where
  terms := m.terms
  predicates := Replacement.lift K m.predicates
  represented := by
    let .intro w (.intro ht hp) := m.represented
    refine .intro (.liftPredicate K w) ?_
    rw [ht, hp]
    exact .intro rfl rfl

def Action.assignTerm {P Q G H s} {h : History S N P G} {k : History S N Q H}
    (t : Term S H s) (m : Action h k) : Action (.ordinary s h) k where
  terms := Scoped.History.assign t m.terms
  predicates := m.predicates
  represented := by
    let .intro w (.intro ht hp) := m.represented
    refine .intro (.assignTerm t w) ?_
    rw [ht, hp]
    exact .intro rfl rfl

def Action.assignPredicate {P Q G H K} {h : History S N P G} {k : History S N Q H}
    (value : Formula S N Q (K ++ H)) (m : Action h k) : Action (.predicate K h) k where
  terms := m.terms
  predicates := Replacement.cons value m.predicates
  represented := by
    let .intro w (.intro ht hp) := m.represented
    refine .intro (.assignPredicate value w) ?_
    rw [ht, hp]
    exact .intro rfl rfl

def argumentMap {P G} (h : History S N P G) : (K : List (Ty S.arity)) -> Substitution S K G ->
    WorldMap (Binding.History.arguments K h) h
  | [], _ => .identity h
  | _ :: K, args => .assignTerm (args .here) (argumentMap h K (fun i => args (.there i)))

theorem argumentMapTerms {P G} (h : History S N P G) (K : List (Ty S.arity)) (args : Substitution S K G) :
    @Eq (Substitution S (K ++ G) G) (argumentMap h K args).terms (appendSubstitution args (identitySubstitution G)) := by
  induction K with
  | nil => rfl
  | cons s K ih =>
    funext t v
    cases v with
    | here => rfl
    | there v => exact congrArg (fun sigma : Substitution S (K ++ G) G => sigma v) (ih (fun i => args (.there i)))

theorem argumentMapPredicates {P G} (h : History S N P G) (K : List (Ty S.arity)) (args : Substitution S K G) :
    @Eq (Replacement S N P P G) (argumentMap h K args).predicates (Replacement.identity P G) := by
  induction K with
  | nil => rfl
  | cons s K ih => exact ih (fun i => args (.there i))

def Action.arguments {P G K} (h : History S N P G) (args : Substitution S K G) : Action (Binding.History.arguments K h) h where
  terms := appendSubstitution args (identitySubstitution G)
  predicates := Replacement.identity P G
  represented := .intro (argumentMap h K args) (.intro (argumentMapTerms h K args).symm (argumentMapPredicates h K args).symm)

theorem Action.applyArguments {P G K} (h : History S N P G) (args : Substitution S K G) (a : Formula S N P (K ++ G)) :
    (Action.arguments h args).apply a = a.openArguments args := by
  change (a.substitute (appendSubstitution args (identitySubstitution G))).replace (Replacement.identity P G) = _
  rw [Formula.replaceIdentity]
  rfl

theorem Action.liftArgumentsIdentity {P G} (h : History S N P G) (K : List (Ty S.arity)) :
    Action.liftArguments K (Action.identity h) = Action.identity (Binding.History.arguments K h) := by
  apply Action.ext
  . exact underIdentity K G
  . exact Replacement.identityMapTerms (captureArguments K G)

theorem Action.liftArgumentsComposition {P Q R G H J} {h : History S N P G} {k : History S N Q H} {l : History S N R J}
    (m : Action h k) (n : Action k l) (K : List (Ty S.arity)) :
    (Action.liftArguments K m).compose (Action.liftArguments K n) = Action.liftArguments K (m.compose n) := by
  apply Action.ext
  . exact underComposition K m.terms n.terms
  . change @Eq (Replacement S N P R (K ++ J))
      (Replacement.compose (Replacement.mapTerms m.predicates (captureArguments K H)) (underArguments K n.terms)
        (Replacement.mapTerms n.predicates (captureArguments K J)))
      (Replacement.mapTerms (Replacement.compose m.predicates n.terms n.predicates) (captureArguments K J))
    rw [Replacement.composeBind, Replacement.mapTermsComposition, captureUnder,
      <- Replacement.mapTermsComposition, <- Replacement.bindMapTerms]
    rfl

theorem Action.argumentsComposition {P Q G H K} {h : History S N P G} {k : History S N Q H}
    (m : Action h k) (args : Substitution S K G) :
    (Action.arguments h args).compose m =
      (Action.liftArguments K m).compose (Action.arguments k (composeSubstitution args m.terms)) := by
  apply Action.ext
  . change @Eq (Substitution S (K ++ G) H)
      (composeSubstitution (appendSubstitution args (identitySubstitution G)) m.terms)
      (composeSubstitution (underArguments K m.terms)
        (appendSubstitution (composeSubstitution args m.terms) (identitySubstitution H)))
    rw [appendComposition, underAppend, Inductive.Positive.argsIdentity]
    rfl
  . change @Eq (Replacement S N P Q H)
      (Replacement.compose (Replacement.identity P G) m.terms m.predicates)
      (Replacement.compose (Replacement.mapTerms m.predicates (captureArguments K H))
        (appendSubstitution (composeSubstitution args m.terms) (identitySubstitution H)) (Replacement.identity Q H))
    rw [Replacement.composeBind, Replacement.identityMapTerms, Replacement.bindLeftIdentity,
      Replacement.composeBind, Replacement.bindRightIdentity, Replacement.mapTermsComposition, captureOpen,
      Replacement.mapTermsIdentity]

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
