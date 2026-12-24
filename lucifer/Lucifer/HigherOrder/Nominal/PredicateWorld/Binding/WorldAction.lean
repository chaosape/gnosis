import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.WorldMap
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Replacement

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

def WorldMap.terms {P Q : List (List (Ty S.arity))} {G H : List (Ty S.arity)}
    {h : History S N P G} {k : History S N Q H} : WorldMap h k -> Substitution S G H
  | .identity _ | .dropPredicate _ _ => Term.var
  | .assignTerm t m => Scoped.History.assign t m.terms
  | .assignPredicate _ m => m.terms
  | .dropOrdinary _ s | .dropFresh _ s _ => weakeningSubstitution s
  | .liftOrdinary s m | .liftFresh s _ m => Substitution.lift s m.terms
  | .liftPredicate _ m => m.terms
  | .compose m n => composeSubstitution m.terms n.terms

def WorldMap.predicates {P Q : List (List (Ty S.arity))} {G H : List (Ty S.arity)}
    {h : History S N P G} {k : History S N Q H} : WorldMap h k -> Replacement S N P Q H
  | .identity _ | .dropOrdinary _ _ | .dropFresh _ _ _ => Replacement.identity _ _
  | .assignTerm _ m => m.predicates
  | .assignPredicate a m => Replacement.cons a m.predicates
  | .dropPredicate _ _ => fun i => .pred (.there i) (formalArguments _ _)
  | .liftOrdinary s m | .liftFresh s _ m => Replacement.mapTerms m.predicates (weakeningSubstitution s)
  | .liftPredicate K m => Replacement.lift K m.predicates
  | .compose m n => Replacement.compose m.predicates n.terms n.predicates

def WorldMap.apply {P Q G H} {h : History S N P G} {k : History S N Q H} (m : WorldMap h k)
    (a : Formula S N P G) : Formula S N Q H := (a.substitute m.terms).replace m.predicates

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
