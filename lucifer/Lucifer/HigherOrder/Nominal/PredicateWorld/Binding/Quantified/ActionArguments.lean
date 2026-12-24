import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.ActionScope

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

def dropArgumentsMap {P G} (h : History S N P G) : (K : List (Ty S.arity)) -> WorldMap h (Binding.History.arguments K h)
  | [] => .identity h
  | s :: K => .compose (dropArgumentsMap h K) (.dropOrdinary _ s)

theorem dropArgumentsTerms {P G} (h : History S N P G) (K : List (Ty S.arity)) :
    @Eq (Substitution S G (K ++ G)) (dropArgumentsMap h K).terms (captureArguments K G) := by
  induction K with
  | nil => rfl
  | cons s K ih =>
    change @Eq (Substitution S G (s :: K ++ G)) (composeSubstitution (dropArgumentsMap h K).terms (weakeningSubstitution s)) _
    rw [ih]
    rfl

theorem dropArgumentsPredicates {P G} (h : History S N P G) (K : List (Ty S.arity)) :
    @Eq (Replacement S N P P (K ++ G)) (dropArgumentsMap h K).predicates (Replacement.identity P (K ++ G)) := by
  induction K with
  | nil => rfl
  | cons s K ih =>
    change @Eq (Replacement S N P P (s :: K ++ G))
      (Replacement.compose (dropArgumentsMap h K).predicates (weakeningSubstitution s) (Replacement.identity P (s :: K ++ G))) _
    rw [ih, Replacement.composeBind, Replacement.identityMapTerms]
    exact Replacement.bindLeftIdentity _

def Action.dropArguments {P G} (h : History S N P G) (K : List (Ty S.arity)) : Action h (Binding.History.arguments K h) where
  terms := captureArguments K G
  predicates := Replacement.identity P (K ++ G)
  represented := .intro (dropArgumentsMap h K) (.intro (dropArgumentsTerms h K).symm (dropArgumentsPredicates h K).symm)

theorem Action.dropOpen {P G K} (h : History S N P G) (args : Substitution S K G) :
    (Action.dropArguments h K).compose (Action.arguments h args) = Action.identity h := by
  apply Action.ext
  . exact captureOpen args
  . change @Eq (Replacement S N P P G) (Replacement.compose (Replacement.identity P (K ++ G)) _ (Replacement.identity P G)) _
    rw [Replacement.composeBind, Replacement.identityMapTerms, Replacement.bindLeftIdentity]
    rfl

theorem Action.dropLift {P Q G H K} {h : History S N P G} {k : History S N Q H} (m : Action h k) :
    (Action.dropArguments h K).compose (m.liftArguments K) = m.compose (Action.dropArguments k K) := by
  apply Action.ext
  . exact captureUnder K m.terms
  . change @Eq (Replacement S N P Q (K ++ H))
      (Replacement.compose (Replacement.identity P (K ++ G)) (underArguments K m.terms) (Replacement.mapTerms m.predicates (captureArguments K H)))
      (Replacement.compose m.predicates (captureArguments K H) (Replacement.identity Q (K ++ H)))
    rw [Replacement.composeBind, Replacement.identityMapTerms, Replacement.bindLeftIdentity,
      Replacement.composeBind, Replacement.bindRightIdentity]

theorem Action.liftDropOpen {P G K} (h : History S N P G) :
    ((Action.dropArguments h K).liftArguments K).compose
      (Action.arguments (Binding.History.arguments K h) (formalArguments K G)) = Action.identity (Binding.History.arguments K h) := by
  apply Action.ext
  . change @Eq (Substitution S (K ++ G) (K ++ G))
      (composeSubstitution (underArguments K (captureArguments K G))
        (appendSubstitution (formalArguments K G) (identitySubstitution (K ++ G)))) _
    rw [underAppend, Inductive.Positive.argsIdentity, appendReconstruct]
    rfl
  . change @Eq (Replacement S N P P (K ++ G))
      (Replacement.compose (Replacement.mapTerms (Replacement.identity P (K ++ G)) (captureArguments K (K ++ G)))
        _ (Replacement.identity P (K ++ G))) _
    rw [Replacement.identityMapTerms, Replacement.composeBind, Replacement.identityMapTerms, Replacement.bindLeftIdentity]
    rfl
end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified
