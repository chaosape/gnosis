import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.WorldLaws

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.CompositionExamples
open Lucifer.HigherOrder.Quantified (identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

def noArguments {G} : Substitution S [] G := fun i => nomatch i

def oneArgument {s G} (t : Term S G s) : Substitution S [s] G :=
  fun i => match i with | .here => t | .there j => nomatch j

/-- The first variable is formal, the second captured. Both cross an ordinary
    binder and a predicate binder, whose own predicate must remain untouched. -/
def mixedClosure (S : Signature) (N : List (Ty S.arity)) (s : Ty S.arity) : Formula S N [] [s,s,s] :=
  .all s (.allPred [] (.tensor (.pred .here noArguments)
    (.fixed (.equal (.var (.there .here)) (.var (.there (.there .here)))))))

theorem mixedCapture (s : Ty S.arity) :
    (Formula.pred .here (oneArgument (.var (.there .here))) : Formula S N [[s]] [s,s]).instantiatePredicate
      (mixedClosure S N s) =
    .all s (.allPred [] (.tensor (.pred .here noArguments)
      (.fixed (.equal (.var (.there (.there .here))) (.var (.there .here)))))) := by
  simp only [Formula.instantiatePredicate, Formula.replace, Replacement.single, mixedClosure,
    Formula.openArguments, Formula.substitute, Inductive.Positive.substituteFormula]
  congr 4
  funext t v
  nomatch v

/-- Two occurrences of a formal argument receive the same supplied term.
    Predicate substitution never generates a new nominal identity. -/
theorem repeatedArgument (s : Ty S.arity) :
    (Formula.pred .here (oneArgument (.var .here)) : Formula S N [[s]] [s]).instantiatePredicate
      (.fixed (.equal (.var .here) (.var .here))) = .fixed (.equal (.var .here) (.var .here)) := rfl

/-- Composition supplies an open closure through a fresh-name history. The
    asserted equation is syntactic; its legal interpretation separately uses
    the already proved signature-support discipline. -/
theorem freshComposition (s : Ty S.arity) (allowed : List.Mem s N)
    (value : Formula S N [] [s]) (a : Formula S N [[]] [s]) :
    let h : History S N [] [s] := .fresh s allowed .empty
    let m : WorldMap (.predicate [] h) h := .assignPredicate value (.identity h)
    ((WorldMap.dropFresh h s allowed).apply (m.apply a)) =
      ((m.compose (.dropFresh h s allowed)).apply a) := WorldMap.applyComposition _ _ _

/-- Substituting the eigenpredicate returns the old context formula exactly,
    even when the replacement itself contains further predicate quantifiers. -/
theorem eigenContext (s : Ty S.arity) (a : Formula S N [] [s,s]) :
    (a.rename (fun i => .there i)).instantiatePredicate (K := [s]) (mixedClosure S N s) = a :=
  a.instantiatePredicateWeaken _

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.CompositionExamples
