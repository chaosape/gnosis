import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Encoding

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
open Inductive.Kernel.Predicate (Slot)
open Inductive.Mutual.Nested
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P Q : List (List (Ty S.arity))} {G H J K : List (Ty S.arity)}

theorem instantiateMapTerms (values : Replacement S N R P G) (sigma : Substitution S G H) :
    @Eq (Replacement S N (R ++ P) P H) (Replacement.mapTerms (instantiate values) sigma)
      (instantiate (values.mapTerms sigma)) := by
  funext K i
  apply Slots.cases (P := R) (Q := P) (k := i)
  . intro J i
    simp only [Replacement.mapTerms, instantiate, Slots.joinLeft]
  . intro J i
    change (instantiate values (Slots.right R i)).substitute (underArguments J sigma) = _
    simp only [instantiate, Slots.joinRight]
    exact congrArg (fun r : Replacement S N P P H => r i) (Replacement.identityMapTerms sigma)

theorem substituteIdentity (b : Bodies S N R P G) : @Eq (Bodies S N R P G) (substitute b (identitySubstitution G)) b := by
  funext K i
  change (b i).substitute (underArguments K (identitySubstitution G)) = _
  rw [underIdentity, Formula.substituteIdentity]

theorem substituteComposition (b : Bodies S N R P G) (sigma : Substitution S G H) (tau : Substitution S H J) :
    @Eq (Bodies S N R P J) (substitute (substitute b sigma) tau) (substitute b (composeSubstitution sigma tau)) := by
  funext K i
  exact ((b i).substituteComposition _ _).trans (congrArg (fun s => (b i).substitute s) (underComposition K sigma tau))

theorem fillSubstitute (b : Bodies S N R P G) (values : Replacement S N R P G) (sigma : Substitution S G H) :
    @Eq (Replacement S N R P H) (Replacement.mapTerms (fill b values) sigma) (fill (substitute b sigma) (values.mapTerms sigma)) := by
  funext K i
  change ((b i).replace _).substitute _ = _
  rw [Formula.replaceSubstitute, Replacement.mapTermsComposition, captureUnder]
  change _ = ((b i).substitute (underArguments K sigma)).replace _
  rw [<- Replacement.mapTermsComposition, instantiateMapTerms]

theorem stepSubstitute (b : Bodies S N R P G) (sigma : Substitution S G H) :
    (step b).substitute sigma = step (substitute b sigma) := by
  rw [step, bundleSubstitute]
  unfold step
  congr 1
  funext K i
  rw [allArgumentsSubstitute]
  change allArguments K (.lolli _ (.pred _ _)) = allArguments K (.lolli _ (.pred _ _))
  congr 3
  funext s v
  exact underFormal sigma v

theorem leastAtSubstitute (b : Bodies S N R P G) (i : Slot R K) (args : Substitution S K G) (sigma : Substitution S G H) :
    (leastAt b i args).substitute sigma = leastAt (substitute b sigma) i (composeSubstitution args sigma) := by
  rw [leastAt, allPredicatesSubstitute]
  change allPredicates R (.lolli (.bang ((step b).substitute sigma)) _) = _
  rw [stepSubstitute]
  rfl

theorem leastOpen (b : Bodies S N R P G) (i : Slot R K) (args : Substitution S K G) :
    (least b i).openArguments args = leastAt b i args := by
  rw [least, Formula.openArguments, leastAtSubstitute, substituteComposition, captureOpen, substituteIdentity]
  have formal : @Eq (Substitution S K G)
      (composeSubstitution (formalArguments K G) (appendSubstitution args (identitySubstitution G))) args := by
    funext s v
    exact appendFormal args (identitySubstitution G) v
  rw [formal]

theorem obligationSubstitute (b : Bodies S N R P G) (values : Replacement S N R P G) (sigma : Substitution S G H) :
    (obligation b values).substitute sigma = obligation (substitute b sigma) (values.mapTerms sigma) := by
  rw [obligation, bundleSubstitute]
  unfold obligation
  congr 1
  funext K i
  rw [allArgumentsSubstitute]
  change allArguments K (.lolli (Replacement.mapTerms (fill b values) sigma i) _) = _
  exact congrArg (fun f : Replacement S N R P H => allArguments K (.lolli (f i) (values.mapTerms sigma i)))
    (fillSubstitute b values sigma)

theorem liftBlockLeft (R : List (List (Ty S.arity))) (rho : Renaming P Q) (i : Slot R K) : liftBlock R rho (Slots.left P i) = Slots.left Q i := by
  induction i with
  | here => rfl
  | there i ih => exact congrArg Slot.there ih

theorem liftBlockRight (R : List (List (Ty S.arity))) (rho : Renaming P Q) (i : Slot P K) : liftBlock R rho (Slots.right R i) = Slots.right R (rho i) := by
  induction R with
  | nil => rfl
  | cons J R ih => exact congrArg Slot.there ih

def rename (b : Bodies S N R P G) (rho : Renaming P Q) : Bodies S N R Q G := fun i => (b i).rename (liftBlock R rho)

theorem instantiateRename (values : Replacement S N R P G) (rho : Renaming P Q) :
    @Eq (Replacement S N (R ++ P) Q G)
      (Replacement.precompose (liftBlock R rho) (instantiate (values.rename rho)))
      (Replacement.rename rho (instantiate values)) := by
  funext K i
  apply Slots.cases (P := R) (Q := P) (k := i)
  . intro J i
    change instantiate (values.rename rho) (liftBlock R rho (Slots.left P i)) = _
    rw [liftBlockLeft]
    simp only [instantiate, Slots.joinLeft, Replacement.rename]
  . intro J i
    change instantiate (values.rename rho) (liftBlock R rho (Slots.right R i)) = _
    rw [liftBlockRight]
    simp only [instantiate, Slots.joinRight, Replacement.rename]
    rfl

theorem fillRename (b : Bodies S N R P G) (values : Replacement S N R P G) (rho : Renaming P Q) :
    @Eq (Replacement S N R Q G) (Replacement.rename rho (fill b values)) (fill (rename b rho) (values.rename rho)) := by
  funext K i
  change ((b i).replace _).rename rho = ((b i).rename _).replace _
  rw [Formula.replaceRename, Formula.renameReplace, Replacement.precomposeMapTerms, instantiateRename,
    Replacement.renameMapTerms]

theorem stepRename (b : Bodies S N R P G) (rho : Renaming P Q) :
    (step b).rename (liftBlock R rho) = step (rename b rho) := by
  rw [step, bundleRename]
  unfold step
  congr 1
  funext K i
  rw [allArgumentsRename]
  change allArguments K (.lolli _ (.pred (liftBlock R rho (Slots.left P i)) _)) = _
  rw [liftBlockLeft]
  rfl

theorem leastAtRename (b : Bodies S N R P G) (rho : Renaming P Q) (i : Slot R K) (args : Substitution S K G) :
    (leastAt b i args).rename rho = leastAt (rename b rho) i args := by
  rw [leastAt, allPredicatesRename]
  change allPredicates R (.lolli (.bang ((step b).rename (liftBlock R rho))) (.pred (liftBlock R rho (Slots.left P i)) args)) = _
  rw [stepRename, liftBlockLeft]
  rfl

theorem renameSubstitute (b : Bodies S N R P G) (rho : Renaming P Q) (sigma : Substitution S G H) :
    @Eq (Bodies S N R Q H) (substitute (rename b rho) sigma) (rename (substitute b sigma) rho) := by
  funext K i
  exact (b i).renameSubstitute _ _

theorem leastRename (b : Bodies S N R P G) (rho : Renaming P Q) :
    @Eq (Replacement S N R Q G) (Replacement.rename rho (least b)) (least (rename b rho)) := by
  funext K i
  change (leastAt (substitute b (captureArguments K G)) i (formalArguments K G)).rename rho = _
  rw [leastAtRename, <- renameSubstitute]
  rfl

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
