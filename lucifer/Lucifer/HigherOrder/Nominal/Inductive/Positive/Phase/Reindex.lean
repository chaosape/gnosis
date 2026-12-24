import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Generic
import Lucifer.HigherOrder.Nominal.Inductive.Positive.Body

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (composeSubstitution)
variable {S : Signature} {N K L G : List (Ty S.arity)}

def reindex (sigma : Substitution S K L) (x : Predicate S N K) : Predicate S N L :=
  fun w args g => x w (composeSubstitution sigma args) g

theorem reindexNatural (sigma : Substitution S K L) {x : Predicate S N K}
    (hx : Natural x) : Natural (reindex sigma x) := by
  intro G H w v a tau legal g h
  have result := hx (composeSubstitution sigma a) tau legal g h
  simpa only [reindex, argsAssociative] using result

theorem reindexClosed (sigma : Substitution S K L) {x : Predicate S N K}
    (hx : Closed x) : Closed (reindex sigma x) := by
  intro G w args g h
  apply hx
  intro H v tau legal d c test
  apply h v tau legal d c
  intro J u rho permitted e he
  apply test u rho permitted e
  simpa only [reindex, argsAssociative] using he

theorem Candidate.reindex {i : Positive.Formula S N K} {x : Predicate S N K}
    (hx : Candidate i x) (sigma : Substitution S K L) :
    Candidate (Positive.substituteFormula sigma i) (reindex sigma x) where
  natural := reindexNatural sigma hx.natural
  closed := reindexClosed sigma hx.closed
  identity := by
    intro G w a
    simpa only [Phase.reindex, Positive.substituteFormulaComposition] using hx.identity w (composeSubstitution sigma a)
  reflects := by
    intro G w a g h
    have result := hx.reflects w (composeSubstitution sigma a) g h
    simpa only [Phase.proof, Positive.substituteFormulaComposition] using result


end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
