import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateReplacement

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G Q H} {k : History S N Q H}

theorem evaluationHere {R J} {l : History S N R J} (f : Expression S N P G)
    (e : Assignment k P G) (m : Action k l) (g : Context S N R J) :
    (f.eval (e.transport m)).predicate l (Action.identity l) g = (f.eval e).predicate l m g := by
  rw [f.natural]
  change (f.eval e).predicate l (m.compose (Action.identity l)) g = _
  rw [Action.rightIdentity]

theorem interpretationFormal {K} (i : Inductive.Kernel.Predicate.Slot P K) (e : Assignment k P G) :
    (interpretation (.pred i (formalArguments K G))).eval (e.arguments K) = e.values i := by
  change ((e.values i).reindex ((Action.dropArguments k K).liftArguments K)).reindex
    (Action.arguments (Binding.History.arguments K k) (composeSubstitution (formalArguments K G) (underArguments K e.terms))) = _
  have formal : @Eq (Substitution S K (K ++ H))
      (composeSubstitution (formalArguments K G) (underArguments K e.terms)) (formalArguments K H) := by
    funext s v
    exact underFormal e.terms v
  rw [formal, Saturated.reindexComposition, Action.liftDropOpen, Saturated.reindexIdentity]

namespace Assignment

def parameter {K} (e : Assignment k P G) (he : e.Represented) (value : Formula S N P (K ++ G)) : Parameter k K where
  label := (e.arguments K).apply value
  candidate := (interpretation value).eval (e.arguments K)
  represents := interpretationRepresents value (e.arguments K) (e.argumentsRepresented K he)
  respectful := interpretationRespectsArguments value e

theorem replacementSingle {K} (e : Assignment k P G) (he : e.Represented) (value : Formula S N P (K ++ G)) :
    e.replacement (Replacement.single value) = e.predicate (e.parameter he value) := by
  apply ext
  . rfl
  . exact Replacement.composeSingle value e.terms e.predicates
  . funext J i
    cases i with
    | here => rfl
    | there i => exact interpretationFormal i e
end Assignment

theorem interpretationInstantiateTerm {s} (a : Formula S N P (s :: G)) (t : Term S G s) (e : Assignment k P G) :
    (interpretation (a.instantiateTerm t)).eval e = (interpretation a).eval (e.term (subst e.terms t)) := by
  rw [Formula.instantiateTerm, interpretationSubstitute]
  congr 1
  apply Assignment.ext
  . funext u v; cases v <;> rfl
  . rfl
  . rfl

theorem interpretationInstantiatePredicate {K} (a : Formula S N (K :: P) G) (value : Formula S N P (K ++ G))
    (e : Assignment k P G) (he : e.Represented) :
    (interpretation (a.instantiatePredicate value)).eval e = (interpretation a).eval (e.predicate (e.parameter he value)) := by
  rw [Formula.instantiatePredicate, interpretationReplace, Assignment.replacementSingle e he]

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
