import Lucifer.HigherOrder.Nominal.Inductive.Positive.Transport
import Lucifer.HigherOrder.Nominal.Inductive.Parameters

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N K G H J : List (Ty S.arity)}

theorem argsIdentity (a : Substitution S K G) :
    @Eq (Substitution S K G) (@composeSubstitution S K G G a (identitySubstitution G)) (@a) := by
  funext s v
  exact substIdentity (a v)

theorem argsAssociative (a : Substitution S K G) (b : Substitution S G H) (c : Substitution S H J) :
    @Eq (Substitution S K J) (@composeSubstitution S K H J (composeSubstitution a b) c)
      (@composeSubstitution S K G J a (composeSubstitution b c)) := by
  funext s v
  exact substComposition (a v) b c

theorem contextIdentity (g : Positive.Context S N G) : substituteContext (identitySubstitution G) g = g := by
  induction g with
  | nil => rfl
  | cons a g ih => simp only [substituteContext, List.map_cons, Positive.substituteFormulaIdentity] at ih |-; exact congrArg (List.cons a) ih

theorem contextComposition (a : Substitution S G H) (b : Substitution S H J) (g : Positive.Context S N G) :
    substituteContext b (substituteContext a g) = substituteContext (composeSubstitution a b) g := by
  induction g with
  | nil => rfl
  | cons c g ih =>
    simp only [substituteContext, List.map_cons, Positive.substituteFormulaComposition] at ih |-
    exact congrArg (List.cons _) ih

/-- A predicate takes its entire typed argument substitution. Its resources
    are formula contexts in one shared world, not separate formula worlds. -/
abbrev Predicate (S : Signature) (N K : List (Ty S.arity)) :=
  {G : List (Ty S.arity)} -> World S N G -> Substitution S K G -> Positive.Context S N G -> Prop

def Included (x y : Predicate S N K) : Prop := forall {G} (w : World S N G) a g, x w a g -> y w a g

def Natural (x : Predicate S N K) : Prop :=
  forall {G H} {w : World S N G} {v : World S N H} (a : Substitution S K G)
    (sigma : Substitution S G H), Admissible w v sigma ->
    forall g, x w a g -> x v (composeSubstitution a sigma) (substituteContext sigma g)

/-- Continuation tests themselves survive legal substitutions. Ordinary
    eigenvariables, fresh declarations and side facts use the same interface. -/
def Tests (x : Predicate S N K) (w : World S N G) (a : Substitution S K G)
    (d : Positive.Context S N G) (c : Positive.Formula S N G) : Prop :=
  forall {H} (v : World S N H) (sigma : Substitution S G H), Admissible w v sigma ->
    forall g, x v (composeSubstitution a sigma) g ->
      Positive.CutFree v (g ++ substituteContext sigma d) (Positive.substituteFormula sigma c)

theorem Tests.here {x : Predicate S N K} {w : World S N G} {a : Substitution S K G} {d c}
    (test : Tests x w a d c) {g} (h : x w a g) : Positive.CutFree w (g ++ d) c := by
  have t := test w (identitySubstitution G) (Admissible.identity w) g
  simp only [argsIdentity, contextIdentity, Positive.substituteFormulaIdentity] at t
  exact t h

theorem Tests.transport {x : Predicate S N K} {w : World S N G} {v : World S N H}
    {a : Substitution S K G} {d c} (test : Tests x w a d c)
    (sigma : Substitution S G H) (legal : Admissible w v sigma) :
    Tests x v (composeSubstitution a sigma) (substituteContext sigma d) (Positive.substituteFormula sigma c) := by
  intro J u tau permitted g h
  rw [argsAssociative] at h
  have result := test u (composeSubstitution sigma tau) (legal.compose permitted) g h
  simpa only [contextComposition, Positive.substituteFormulaComposition] using result

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
