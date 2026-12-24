import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateGenericOperations

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G} {world : History S N P G} {s : Ty S.arity}

theorem Realizes.blockRight (allowed : List.Mem s N) (bodies : Context S N P (s :: G)) {g : Context S N P G}
    {b : Formula S N P (s :: G)} (h : Realizes (.fresh s allowed world) (bodies ++ weakenTerm s g) b) :
    Realizes world (bodies.map (.nabla s allowed) ++ g) (.nabla s allowed b) := by
  intro Q H k e ea he R J l m d hd
  have value : (((contextExpression (bodies ++ weakenTerm s g)).nabla s allowed).eval e).predicate l m d :=
    contextBlock allowed bodies g e l m d hd
  refine @closeLeast S N Q H k (block s allowed (contextExpression (bodies ++ weakenTerm s g)) e)
    (((interpretation b).nabla s allowed).eval e).predicate (closeClosed _) ?_ R J l m d @value
  intro T L v n q hq
  let .intro bs (.intro tail (.intro eq opened)) := hq
  subst q
  apply enter (blockNatural s allowed (interpretation b) e)
  refine .intro bs (.intro tail (.intro rfl ?_))
  exact h ((e.transport n).fresh s allowed)
    ((ea.transport n).fresh s allowed)
    (Assignment.freshRepresented s allowed (Assignment.representedTransport @he _)) _ (Action.identity _) _ opened

theorem Realizes.blockLeft (allowed : List.Mem s N) (bodies : Context S N P (s :: G)) {g : Context S N P G}
    {c : Formula S N P G} (h : Realizes (.fresh s allowed world) (bodies ++ weakenTerm s g) (c.substitute (weakeningSubstitution s))) :
    Realizes world (bodies.map (.nabla s allowed) ++ g) c := by
  intro Q H k e ea he R J l m d hd
  have value : (((contextExpression (bodies ++ weakenTerm s g)).nabla s allowed).eval e).predicate l m d :=
    contextBlock allowed bodies g e l m d hd
  refine @closeLeast S N Q H k (block s allowed (contextExpression (bodies ++ weakenTerm s g)) e)
    ((interpretation c).eval e).predicate ((interpretation c).eval e).closed ?_ R J l m d @value
  intro T L v n q hq
  let .intro bs (.intro tail (.intro eq opened)) := hq
  subst q
  have result := h ((e.transport n).fresh s allowed)
    ((ea.transport n).fresh s allowed)
    (Assignment.freshRepresented s allowed (Assignment.representedTransport @he _)) _ (Action.identity _) _ opened
  rw [interpretationWeakenFresh, evaluationHere, Expression.natural] at result
  exact dischargeFresh ((interpretation c).eval e).closed ((interpretation c).eval e).natural allowed n result

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
