import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.EqualityOperator
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Substitution

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N K : List (Ty S.arity)}

def empty : Predicate S N K := fun _ _ g => g = []
def unit : Predicate S N K := close empty
def bottom : Predicate S N K := close (fun _ _ _ => False)
def greatest : Predicate S N K := fun _ _ _ => True

theorem emptyNatural : Natural (empty : Predicate S N K) := by
  intro G H w v a sigma legal g h
  subst g
  rfl

theorem unitCandidate : EqualityCandidate (.one : Formula S N K) unit where
  natural := closeNatural _
  closed := closeClosed _
  respectful := closeRespectful (fun _ _ _ _ _ h => h)
  identity := by
    intro G w a H v sigma legal d c test
    have result := Positive.Derives.oneL (test.here (show empty v (composeSubstitution a sigma) [] from rfl))
    simpa only [substituteContext, List.map_cons, List.map_nil, substituteFormula, List.nil_append, List.singleton_append] using result
  reflects := closeLeast (proofClosed .one) (by
    intro G w a g h
    subst g
    exact Positive.Derives.oneR)

theorem bottomCandidate : EqualityCandidate (.zero : Formula S N K) bottom where
  natural := closeNatural _
  closed := closeClosed _
  respectful := closeRespectful (fun _ _ _ _ _ h => h)
  identity := by
    intro G w a H v sigma legal d c test
    exact Positive.Derives.zeroL
  reflects := closeLeast (proofClosed .zero) (fun _ _ _ h => h.elim)

theorem greatestCandidate : EqualityCandidate (.top : Formula S N K) greatest where
  natural := fun _ _ _ _ _ => True.intro
  closed := fun _ _ _ _ => True.intro
  respectful := fun _ _ _ _ _ _ => True.intro
  identity := fun _ _ => True.intro
  reflects := fun _ _ _ _ => Positive.Derives.topR

/-- Tests carry a reusable side fact and consume only the empty generator.
    Continuation closure then restores the linear test assumption by test-left. -/
def factGenerator (f : Fact S N K) : Predicate S N K := fun w a g =>
  g = [] /\ w.Proves (f.substitute a)

def test (f : Fact S N K) : Predicate S N K := close (factGenerator f)

theorem factGeneratorNatural (f : Fact S N K) : Natural (factGenerator f) := by
  intro G H w v a sigma legal g h
  let .intro empty fact := h
  subst g
  refine .intro rfl ?_
  let .intro map eq := legal
  rw [<- eq]
  have result := map.transport fact
  simpa only [Fact.substituteComposition] using result

theorem factGeneratorRespectful (f : Fact S N K) : Respectful (factGenerator f) := by
  intro G w a b related g h
  refine .intro h.left ?_
  cases f with
  | equal t u => exact .trans (.symm (termCongruence related t)) (.trans h.right (termCongruence related u))
  | fresh allowed n v => exact .freshCongr (termCongruence related n) (termCongruence related v) h.right

theorem testCandidate (f : Fact S N K) : EqualityCandidate (Positive.testFormula f) (test f) where
  natural := closeNatural _
  closed := closeClosed _
  respectful := closeRespectful (factGeneratorRespectful f)
  identity := by
    intro G w a H v sigma legal d c consumer
    let fact := f.substitute (composeSubstitution a sigma)
    have later : Tests (factGenerator f) (v.assume fact)
        (composeSubstitution (composeSubstitution a sigma) (identitySubstitution H))
        (substituteContext (identitySubstitution H) d) (substituteFormula (identitySubstitution H) c) :=
      consumer.transport (identitySubstitution H) ((Admissible.identity v).assume fact)
    simp only [argsIdentity, contextIdentity, Positive.substituteFormulaIdentity] at later
    have premise := later.here (show factGenerator f (v.assume fact) (composeSubstitution a sigma) [] from
      .intro rfl (.hyp (.head _)))
    have result := Positive.Derives.testL fact premise
    simpa only [substituteContext, List.map_cons, List.map_nil, Positive.substituteFormulaComposition,
      <- Positive.testFormulaSubstitution, List.nil_append, List.singleton_append, fact, Fact.substituteComposition] using result
  reflects := closeLeast (proofClosed (Positive.testFormula f)) (by
    intro G w a g h
    let .intro empty fact := h
    subst g
    cases f with
    | equal t u => exact Positive.Derives.equalR fact .oneR
    | fresh allowed n v => exact Positive.Derives.freshR fact .oneR)

theorem unitReindex {L} (sigma : Substitution S K L) :
    @Eq (Predicate S N L) (reindex sigma unit) unit := by
  simp only [unit, closeReindex]
  rfl

theorem bottomReindex {L} (sigma : Substitution S K L) :
    @Eq (Predicate S N L) (reindex sigma bottom) bottom := by
  simp only [bottom, closeReindex]
  rfl

theorem testSubstitution {L} (sigma : Substitution S K L) (f : Fact S N K) :
    @Eq (Predicate S N L) (test (f.substitute sigma)) (reindex sigma (test f)) := by
  simp only [test, closeReindex]
  have generators : @Eq (Predicate S N L) (factGenerator (f.substitute sigma))
      (reindex sigma (factGenerator f)) := by
    funext G w a g
    simp only [factGenerator, reindex, Fact.substituteComposition]
  exact congrArg (@close S N L) generators

end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
