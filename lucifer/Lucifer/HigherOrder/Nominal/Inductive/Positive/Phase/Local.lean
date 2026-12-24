import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Context

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution liftSubstitution)
variable {S : Signature} {N K G : List (Ty S.arity)}

def Local (w : World S N G) (a : Substitution S K G) (x y : Predicate S N K) : Prop :=
  forall {H} (v : World S N H) (sigma : Substitution S G H), Admissible w v sigma ->
    forall g, x v (composeSubstitution a sigma) g -> y v (composeSubstitution a sigma) g

theorem Local.here {w : World S N G} {a : Substitution S K G} {x y : Predicate S N K}
    (h : Local w a x y) {g} (hx : x w a g) : y w a g := by
  have result := h w (identitySubstitution G) (Admissible.identity w) g
  simp only [argsIdentity] at result
  exact result hx

theorem localClose {w : World S N G} {a : Substitution S K G} {x y : Predicate S N K}
    (hy : Closed y) (h : Local w a x y) {g} (hg : close x w a g) : y w a g := by
  apply hy
  intro H v sigma legal d c test
  apply hg v sigma legal d c
  intro J u tau permitted e he
  apply test u tau permitted e
  rw [argsAssociative] at he |-
  exact h u (composeSubstitution sigma tau) (legal.compose permitted) e he

theorem localTensor {w : World S N G} {a : Substitution S K G} {x y z : Predicate S N K}
    (hz : Closed z)
    (k : forall {H} (v : World S N H) (sigma : Substitution S G H), Admissible w v sigma ->
      forall d e, x v (composeSubstitution a sigma) d -> y v (composeSubstitution a sigma) e ->
        z v (composeSubstitution a sigma) (d ++ e))
    {g} (hg : tensor x y w a g) : z w a g := by
  apply localClose hz _ hg
  intro H v sigma legal f hf
  let .intro d (.intro e (.intro eq (.intro hd he))) := hf
  subst f
  exact k v sigma legal d e hd he

/-- Closed predicates inherit the existing empty or nonempty block discharge
    rule. No substitution from a fresh declaration to an ordinary variable is used. -/
theorem dischargeFresh {s} (allowed : List.Mem s N) {x : Predicate S N K}
    (hx : Closed x) (nx : Natural x) {w : World S N G} {a : Substitution S K G}
    {bodies : Context S N (s :: G)} {d : Context S N G}
    (h : x (w.fresh s allowed) (composeSubstitution a (weakeningSubstitution s))
      (bodies ++ weakenContext s d)) : x w a (bodies.map (.nabla s allowed) ++ d) := by
  apply hx
  intro H v sigma legal e c test
  have value := nx _ (liftSubstitution s sigma) (legal.liftFresh s allowed) _ h
  have transported : Tests x (v.fresh s allowed)
      (composeSubstitution (composeSubstitution a sigma) (weakeningSubstitution s))
      (weakenContext s e) (weakenFormula s c) :=
    test.transport (weakeningSubstitution s) (Admissible.fresh v s allowed)
  have argsEq : @Eq (Substitution S K (s :: H))
      (composeSubstitution (composeSubstitution a (weakeningSubstitution s)) (liftSubstitution s sigma))
      (composeSubstitution (composeSubstitution a sigma) (weakeningSubstitution s)) := by
    funext t i
    simp only [composeSubstitution, Quantified.substituteByWeakening]
    exact substWeaken (a i) sigma
  rw [argsEq] at value
  have result := Derives.blockL (bodies := substituteContext (liftSubstitution s sigma) bodies)
    (Gamma := substituteContext sigma d ++ e) (C := c) (g := v) (allowed := allowed)
    (by simpa only [substituteContext, weakenContext, List.map_append, List.map_map, Function.comp_def,
      substituteWeakeningCommutes, List.append_assoc] using transported.here value)
  simpa only [substituteContext, List.map_append, List.map_map, Function.comp_def,
    substituteFormula, List.append_assoc] using result

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
