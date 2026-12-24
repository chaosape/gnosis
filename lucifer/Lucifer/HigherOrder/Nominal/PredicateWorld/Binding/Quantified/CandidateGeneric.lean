import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateExpression
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateFreshAssignment

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
variable {S : Signature} {N : List (Ty S.arity)} {P G Q H} {k : History S N Q H}

/-- The selected resources are opened together. Each residual resource is
    weakened into that same fresh world; no nominal identity is duplicated. -/
def block (s : Ty S.arity) (allowed : List.Mem s N) (f : Expression S N P (s :: G))
    (e : Assignment k P G) : Predicate k := fun l m g =>
  exists bodies d, g = bodies.map (.nabla s allowed) ++ d /\
    (f.eval ((e.transport m).fresh s allowed)).predicate (.fresh s allowed l) (Action.identity _)
      (bodies ++ weakenTerm s d)

theorem blockNatural (s : Ty S.arity) (allowed : List.Mem s N) (f : Expression S N P (s :: G))
    (e : Assignment k P G) : Natural (block s allowed f e) := by
  intro R T J L l v m n g member
  let .intro bodies (.intro d (.intro eq hb)) := member
  subst g
  refine .intro ((n.liftFresh s allowed).context bodies) (.intro (n.context d) (.intro ?_ ?_))
  . simp only [Action.context, List.map_append, List.map_map, Function.comp_def, Action.applyNabla]
  . have value := (f.eval ((e.transport m).fresh s allowed)).natural (Action.identity _) (n.liftFresh s allowed) _ hb
    rw [Action.leftIdentity] at value
    rw [<- Assignment.transportComposition, <- Assignment.freshTransport, f.natural]
    change (f.eval ((e.transport m).fresh s allowed)).predicate _
      ((n.liftFresh s allowed).compose (Action.identity _)) _
    rw [Action.rightIdentity]
    simpa only [Action.contextAppend, Action.liftFreshContext] using value

def Expression.nabla (s : Ty S.arity) (allowed : List.Mem s N) (f : Expression S N P (s :: G)) : Expression S N P G where
  eval := fun e => Saturated.closure (block s allowed f e)
  natural := by
    intro Q R H J k l e m
    apply Saturated.ext
    apply Eq.trans (b := @close S N R J l (reindex m (block s allowed f e)))
    . apply congrArg (fun x : Predicate l => @close S N R J l x)
      funext T L v n g
      simp only [block, reindex, Assignment.transportComposition]
    . exact closeReindex m _

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
