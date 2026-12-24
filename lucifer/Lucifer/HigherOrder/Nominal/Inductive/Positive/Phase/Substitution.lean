import Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase.Reindex

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
open Equational
open Lucifer.HigherOrder.Quantified (composeSubstitution liftSubstitution weakeningSubstitution)
variable {S : Signature} {N K L G H : List (Ty S.arity)}

theorem closeReindex (sigma : Substitution S K L) (x : Predicate S N K) :
    @Eq (Predicate S N L) (reindex sigma (close x)) (close (reindex sigma x)) := by
  funext G w a g
  apply propext
  constructor
  . intro h H v tau legal d c test
    apply h v tau legal d c
    intro J u rho permitted e he
    apply test u rho permitted e
    simpa only [reindex, argsAssociative] using he
  . intro h H v tau legal d c test
    apply h v tau legal d c
    intro J u rho permitted e he
    apply test u rho permitted e
    simpa only [reindex, argsAssociative] using he

theorem reindexComposition (sigma : Substitution S K L) (tau : Substitution S L G) (x : Predicate S N K) :
    @Eq (Predicate S N G) (reindex tau (reindex sigma x)) (reindex (composeSubstitution sigma tau) x) := by
  funext H w a g
  simp only [reindex, argsAssociative]

theorem proofSubstitution (sigma : Substitution S K L) (i : Positive.Formula S N K) :
    @Eq (Predicate S N L) (proof (Positive.substituteFormula sigma i)) (reindex sigma (proof i)) := by
  funext G w a g
  simp only [proof, reindex, Positive.substituteFormulaComposition]

theorem tensorReindex (sigma : Substitution S K L) (x y : Predicate S N K) :
    @Eq (Predicate S N L) (reindex sigma (tensor x y)) (tensor (reindex sigma x) (reindex sigma y)) :=
  closeReindex sigma (product x y)

theorem plusReindex (sigma : Substitution S K L) (x y : Predicate S N K) :
    @Eq (Predicate S N L) (reindex sigma (plus x y)) (plus (reindex sigma x) (reindex sigma y)) := closeReindex sigma (union x y)

theorem bangReindex (sigma : Substitution S K L) (x : Predicate S N K) :
    @Eq (Predicate S N L) (reindex sigma (bang x)) (bang (reindex sigma x)) := closeReindex sigma (reusable x)

theorem arrowReindex (sigma : Substitution S K L) (x y : Predicate S N K) :
    @Eq (Predicate S N L) (reindex sigma (arrow x y)) (arrow (reindex sigma x) (reindex sigma y)) := by
  funext G w a g
  apply propext
  constructor
  all_goals
    intro h H v tau legal d hd
    have result := h v tau legal d
    simp only [reindex, argsAssociative] at result hd |-
    exact result hd

theorem lolliReindex (sigma : Substitution S K L) (x y : Predicate S N K) :
    @Eq (Predicate S N L) (reindex sigma (lolli x y)) (lolli (reindex sigma x) (reindex sigma y)) := by
  unfold lolli
  rw [closeReindex, arrowReindex]

theorem liftExtend (s : Ty S.arity) (sigma : Substitution S K L) (a : Substitution S L G) (t : Term S G s) :
    @Eq (Substitution S (s :: K) G)
      (@composeSubstitution S (s :: K) (s :: L) G (liftSubstitution s sigma) (extend a t))
      (@extend S K G s (composeSubstitution sigma a) t) := by
  funext r v
  cases v with
  | here => rfl
  | there v =>
    change subst (extend a t) (weaken s (sigma v)) = subst a (sigma v)
    rw [<- Quantified.substituteByWeakening, substComposition]
    rfl

theorem everyReindex (s : Ty S.arity) (sigma : Substitution S K L) (x : Predicate S N (s :: K)) :
    @Eq (Predicate S N L) (reindex sigma (every x)) (every (reindex (liftSubstitution s sigma) x)) := by
  funext G w a g
  apply propext
  constructor
  all_goals
    intro h H v tau legal t
    have result := h v tau legal t
    simpa only [reindex, liftExtend, argsAssociative] using result

theorem allReindex (s : Ty S.arity) (sigma : Substitution S K L) (x : Predicate S N (s :: K)) :
    @Eq (Predicate S N L) (reindex sigma (all x)) (all (reindex (liftSubstitution s sigma) x)) := by
  unfold all
  rw [closeReindex, everyReindex]

theorem someReindex (s : Ty S.arity) (sigma : Substitution S K L) (x : Predicate S N (s :: K)) :
    @Eq (Predicate S N L) (reindex sigma (some x)) (some (reindex (liftSubstitution s sigma) x)) := by
  funext G w a g
  simp only [reindex, some, liftExtend]

theorem exReindex (s : Ty S.arity) (sigma : Substitution S K L) (x : Predicate S N (s :: K)) :
    @Eq (Predicate S N L) (reindex sigma (ex x)) (ex (reindex (liftSubstitution s sigma) x)) := by
  unfold ex
  rw [closeReindex, someReindex]

theorem blockReindex (s : Ty S.arity) (allowed : List.Mem s N) (sigma : Substitution S K L)
    (x : Predicate S N (s :: K)) :
    @Eq (Predicate S N L) (reindex sigma (block allowed x)) (block allowed (reindex (liftSubstitution s sigma) x)) := by
  funext G w a g
  simp only [reindex, block, Scoped.liftComposition]

theorem nablaReindex (s : Ty S.arity) (allowed : List.Mem s N) (sigma : Substitution S K L)
    (x : Predicate S N (s :: K)) :
    @Eq (Predicate S N L) (reindex sigma (nabla allowed x)) (nabla allowed (reindex (liftSubstitution s sigma) x)) := by
  unfold nabla
  rw [closeReindex, blockReindex]


end Lucifer.HigherOrder.Nominal.Inductive.Positive.Phase
