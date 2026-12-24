import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Quantifiers

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (composeSubstitution liftSubstitution weakeningSubstitution)
variable {S : Signature} {N K : List (Ty S.arity)} {s : Ty S.arity}

/-- One fresh declaration opens the entire selected resource block. The
    residual context is weakened once into that same world. -/
def block (allowed : List.Mem s N) (x : Predicate S N (s :: K)) : Predicate S N K :=
  fun {G} w a g => Exists fun bodies : Positive.Context S N (s :: G) =>
    Exists fun d : Positive.Context S N G =>
      g = bodies.map (Positive.Formula.nabla s allowed) ++ d /\
      x (w.fresh s allowed) (liftSubstitution s a) (bodies ++ Positive.weakenContext s d)

def nabla (allowed : List.Mem s N) (x : Predicate S N (s :: K)) : Predicate S N K :=
  close (block allowed x)

theorem blockNatural (allowed : List.Mem s N) {x : Predicate S N (s :: K)}
    (hx : Natural x) : Natural (block allowed x) := by
  intro G H w v a sigma legal g h
  let .intro bodies (.intro d (.intro eq body)) := h
  subst g
  refine .intro (substituteContext (liftSubstitution s sigma) bodies)
    (.intro (substituteContext sigma d) (.intro ?_ ?_))
  . simp only [substituteContext, List.map_append, List.map_map, Function.comp_def, Positive.substituteFormula]
  . have result := hx (liftSubstitution s a) (liftSubstitution s sigma) (legal.liftFresh s allowed) _ body
    simpa only [Scoped.liftComposition, substituteContext, Positive.weakenContext, List.map_append, List.map_map,
      Function.comp_def, substituteWeakeningCommutes] using result

namespace Candidate
variable {i : Positive.Formula S N (s :: K)} {x : Predicate S N (s :: K)}

theorem nabla (allowed : List.Mem s N) (hx : Candidate i x) :
    Candidate (.nabla s allowed i) (Phase.nabla allowed x) where
  natural := closeNatural _
  closed := closeClosed _
  identity := by
    intro G w a
    apply enter (blockNatural allowed hx.natural)
    refine .intro [Positive.substituteFormula (liftSubstitution s a) i] (.intro [] (.intro rfl ?_))
    exact hx.identity (w.fresh s allowed) (liftSubstitution s a)
  reflects := closeLeast (proofClosed (.nabla s allowed i)) (by
    intro G w a g h
    let .intro bodies (.intro d (.intro eq body)) := h
    subst g
    exact .blockR (hx.reflects (w.fresh s allowed) (liftSubstitution s a) _ body))

end Candidate
end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
