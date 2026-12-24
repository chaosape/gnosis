import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Connectives

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Scoped (freshTerm)
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution
  weakeningSubstitution instantiateSubstitution)
variable {S : Signature} {N K G H : List (Ty S.arity)} {s : Ty S.arity}

def extend (a : Substitution S K G) (t : Term S G s) : Substitution S (s :: K) G :=
  fun v => match v with | .here => t | .there i => a i

theorem extendComposition (a : Substitution S K G) (t : Term S G s) (sigma : Substitution S G H) :
    @Eq (Substitution S (s :: K) H) (@composeSubstitution S (s :: K) G H (extend a t) sigma)
      (@extend S K H s (composeSubstitution a sigma) (subst sigma t)) := by
  funext r v
  cases v <;> rfl

theorem extendFresh (a : Substitution S K G) :
    @Eq (Substitution S (s :: K) (s :: G))
      (@extend S K (s :: G) s (composeSubstitution a (weakeningSubstitution s)) (freshTerm s))
      (@liftSubstitution S K G s a) := by
  funext r v
  cases v with
  | here => rfl
  | there v => exact Quantified.substituteByWeakening s (a v)

theorem instantiateArguments (a : Substitution S K G) (t : Term S G s) (i : Positive.Formula S N (s :: K)) :
    Positive.instantiate s t (Positive.substituteFormula (liftSubstitution s a) i) =
      Positive.substituteFormula (extend a t) i := by
  rw [Positive.instantiate, Positive.substituteFormulaComposition]
  congr 1
  funext r v
  cases v with
  | here => rfl
  | there v => exact instantiateWeaken (a v) t

/-- Universal interpretation ranges over terms after any legal substitution.
    Ordinary extension supplies an eigenvariable even for an uninhabited type. -/
def every (x : Predicate S N (s :: K)) : Predicate S N K := fun {G} w a g =>
  forall {H} (v : World S N H) (sigma : Substitution S G H), Admissible w v sigma ->
    forall t : Term S H s, x v (extend (composeSubstitution a sigma) t) (substituteContext sigma g)

def some (x : Predicate S N (s :: K)) : Predicate S N K := fun w a g =>
  Exists fun t : Term S _ s => x w (extend a t) g

def all (x : Predicate S N (s :: K)) : Predicate S N K := close (every x)
def ex (x : Predicate S N (s :: K)) : Predicate S N K := close (some x)

theorem everyNatural (x : Predicate S N (s :: K)) : Natural (every x) := by
  intro G H w v a sigma legal g h J u tau permitted t
  rw [contextComposition, argsAssociative]
  exact h u (composeSubstitution sigma tau) (legal.compose permitted) t

theorem someNatural {x : Predicate S N (s :: K)} (hx : Natural x) : Natural (some x) := by
  intro G H w v a sigma legal g h
  let .intro t ht := h
  refine .intro (subst sigma t) ?_
  have result := hx (extend a t) sigma legal g ht
  rwa [extendComposition] at result

namespace Candidate
variable {i : Positive.Formula S N (s :: K)} {x : Predicate S N (s :: K)}

theorem all (hx : Candidate i x) : Candidate (.all s i) (Phase.all x) where
  natural := closeNatural _
  closed := closeClosed _
  identity := by
    intro G w a
    apply enter (everyNatural x)
    intro H v sigma legal t
    apply hx.closed
    intro J u tau permitted d c test
    have h := test.here (hx.identity u (composeSubstitution (extend (composeSubstitution a sigma) t) tau))
    rw [extendComposition, argsAssociative] at h
    have result := Positive.Derives.allL (Gamma := d) (t := subst tau t)
      (A := Positive.substituteFormula (liftSubstitution s (composeSubstitution a (composeSubstitution sigma tau))) i)
      (by simpa only [instantiateArguments, List.singleton_append] using h)
    simpa only [substituteContext, List.map_cons, List.map_nil, Positive.substituteFormulaComposition,
      Positive.substituteFormula, Scoped.liftComposition, argsAssociative, List.singleton_append] using result
  reflects := closeLeast (proofClosed (.all s i)) (by
    intro G w a g h
    apply Positive.Derives.allR
    have value := h (w.ordinary s) (weakeningSubstitution s) (Admissible.ordinary w s) (freshTerm s)
    rw [extendFresh] at value
    exact hx.reflects (w.ordinary s) (liftSubstitution s a) _ value)

theorem ex (hx : Candidate i x) : Candidate (.ex s i) (Phase.ex x) where
  natural := closeNatural _
  closed := closeClosed _
  identity := by
    intro G w a H v sigma legal d c test
    have transported : Tests (some x) (v.ordinary s)
        (composeSubstitution (composeSubstitution a sigma) (weakeningSubstitution s))
        (Positive.weakenContext s d) (Positive.weakenFormula s c) :=
      test.transport (weakeningSubstitution s) (Admissible.ordinary v s)
    have witness : some x (v.ordinary s) (composeSubstitution (composeSubstitution a sigma) (weakeningSubstitution s))
        [Positive.substituteFormula (liftSubstitution s (composeSubstitution a sigma)) i] := by
      refine .intro (freshTerm s) ?_
      rw [extendFresh]
      exact hx.identity _ _
    have premise := transported.here witness
    have result := Positive.Derives.exL (g := v) (m := .free) (Gamma := d) (C := c)
      (A := Positive.substituteFormula (liftSubstitution s (composeSubstitution a sigma)) i)
      (by simpa only [Positive.instantiate, Positive.instantiateWeakenFormula, List.singleton_append] using premise)
    simpa only [substituteContext, List.map_cons, List.map_nil, Positive.substituteFormula,
      Positive.substituteFormulaComposition, Scoped.liftComposition, List.singleton_append] using result
  reflects := closeLeast (proofClosed (.ex s i)) (by
    intro G w a g h
    let .intro t ht := h
    apply Positive.Derives.exR (t := t)
    rw [instantiateArguments]
    exact hx.reflects w (extend a t) g ht)

end Candidate
end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
