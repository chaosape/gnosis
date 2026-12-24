import Lucifer.HigherOrder.Nominal.Inductive.Phase.EqualityOperator
import Lucifer.HigherOrder.Nominal.Inductive.Phase.Substitution

namespace Lucifer.HigherOrder.Nominal.Inductive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (composeSubstitution liftSubstitution)
variable {S : Signature} {N K L G H : List (Ty S.arity)}

/-- Formula congruence is quantified after substitution. Consequently this
    law does not require equal substitutions to factor through sigma. -/
theorem equalProofSubstitution (sigma : Substitution S K L) (i : Scoped.Formula S N K) :
    @Eq (Predicate S N L) (equalProof (Scoped.substituteFormula sigma i))
      (reindex sigma (equalProof i)) := by
  funext G w a g
  simp only [equalProof, reindex, Scoped.substituteFormulaComposition, argsAssociative]

/-- Operator interpretation commutes with capture-avoiding term substitution,
    including substitutions under ordinary and synchronized generic binders. -/
theorem equalityInterpretSubstitution (b : Body S N K G) (x : Predicate S N K) (sigma : Substitution S G H) :
    @Eq (Predicate S N H) (equalityInterpret x (b.substitute sigma)) (reindex sigma (equalityInterpret x b)) := by
  induction b generalizing H with
  | recur args => exact (reindexComposition args sigma x).symm
  | fixed a => exact equalProofSubstitution sigma a
  | tensor a b ha hb =>
    simp only [Body.substitute, equalityInterpret, ha, hb, tensorReindex]
  | conj a b ha hb =>
    simp only [Body.substitute, equalityInterpret, ha, hb]
    rfl
  | plus a b ha hb => simp only [Body.substitute, equalityInterpret, ha, hb, plusReindex]
  | lolli a b hb => simp only [Body.substitute, equalityInterpret, equalProofSubstitution, hb, lolliReindex]
  | bang a ha => simp only [Body.substitute, equalityInterpret, ha, bangReindex]
  | all s a ha => simp only [Body.substitute, equalityInterpret, ha, allReindex]
  | ex s a ha => simp only [Body.substitute, equalityInterpret, ha, exReindex]
  | nabla s allowed a ha => simp only [Body.substitute, equalityInterpret, ha, nablaReindex]

/-- Predicate composition has the same meaning whether performed on syntax
    first or on the interpreted candidate operator. -/
theorem equalityInterpretBind (a : Body S N K G) (b : Body S N L K) (x : Predicate S N L) :
    @Eq (Predicate S N G) (equalityInterpret x (Body.bind b a)) (equalityInterpret (equalityInterpret x b) a) := by
  induction a with
  | recur args => exact equalityInterpretSubstitution b x args
  | fixed => rfl
  | tensor a b ha hb | conj a b ha hb | plus a b ha hb => simp only [Body.bind, equalityInterpret, ha, hb]
  | lolli a b hb | bang b hb => simp only [Body.bind, equalityInterpret, hb]
  | all s a ha | ex s a ha | nabla s allowed a ha => simp only [Body.bind, equalityInterpret, ha]

end Lucifer.HigherOrder.Nominal.Inductive.Phase
