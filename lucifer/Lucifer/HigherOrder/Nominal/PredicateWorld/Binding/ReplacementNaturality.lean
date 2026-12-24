import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.ArgumentLaws

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
open Inductive.Kernel.Predicate (Slot)
open Lucifer.HigherOrder.Quantified (composeSubstitution weakeningSubstitution liftSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

theorem Formula.replaceSubstitute {P G} (a : Formula S N P G) {Q H}
    (r : Replacement S N P Q G) (sigma : Substitution S G H) :
    (a.replace r).substitute sigma = (a.substitute sigma).replace (r.mapTerms sigma) := by
  induction a generalizing Q H with
  | fixed a => rfl
  | pred i args => exact (r i).openSubstitution args sigma
  | tensor a b ih jh | lolli a b ih jh | conj a b ih jh | plus a b ih jh => simp only [replace, substitute, ih, jh]
  | bang a ih => simp only [replace, substitute, ih]
  | all s a ih | ex s a ih | nabla s allowed a ih =>
    simp only [replace, substitute, ih, Replacement.mapTermsComposition, weakenLift]
  | allPred K a ih | exPred K a ih => simp only [replace, substitute, ih, Replacement.liftMapTerms]

def Replacement.rename {P Q R G} (rho : Renaming Q R) (r : Replacement S N P Q G) : Replacement S N P R G :=
  fun i => (r i).rename rho

def Replacement.precompose {P Q R G} (rho : Renaming P Q) (r : Replacement S N Q R G) : Replacement S N P R G :=
  fun i => r (rho i)

theorem Replacement.renameMapTerms {P Q R G H} (rho : Renaming Q R) (r : Replacement S N P Q G) (sigma : Substitution S G H) :
    @Eq (Replacement S N P R H) (Replacement.rename rho (r.mapTerms sigma))
      (Replacement.mapTerms (Replacement.rename rho r) sigma) := by
  funext K i
  exact ((r i).renameSubstitute rho _).symm

theorem Replacement.renameLift {P Q R G} (K : List (Ty S.arity)) (rho : Renaming Q R) (r : Replacement S N P Q G) :
    @Eq (Replacement S N (K :: P) (K :: R) G) (Replacement.rename (liftRenaming K rho) (Replacement.lift K r))
      (Replacement.lift K (Replacement.rename rho r)) := by
  funext J i
  cases i with
  | here => rfl
  | there i =>
    change ((r i).rename _).rename _ = ((r i).rename _).rename _
    rw [Formula.renameComposition, Formula.renameComposition]
    rfl

theorem Replacement.precomposeMapTerms {P Q R G H} (rho : Renaming P Q) (r : Replacement S N Q R G) (sigma : Substitution S G H) :
    @Eq (Replacement S N P R H) (Replacement.precompose rho (r.mapTerms sigma))
      (Replacement.mapTerms (Replacement.precompose rho r) sigma) := rfl

theorem Replacement.precomposeLift {P Q R G} (K : List (Ty S.arity)) (rho : Renaming P Q) (r : Replacement S N Q R G) :
    @Eq (Replacement S N (K :: P) (K :: R) G) (Replacement.precompose (liftRenaming K rho) (Replacement.lift K r))
      (Replacement.lift K (Replacement.precompose rho r)) := by
  funext J i
  cases i <;> rfl

theorem Formula.renameOpen {P Q K G} (a : Formula S N P (K ++ G)) (rho : Renaming P Q) (args : Substitution S K G) :
    (a.openArguments args).rename rho = (a.rename rho).openArguments args := (a.renameSubstitute rho _).symm

theorem Formula.replaceRename {P G} (a : Formula S N P G) {Q R} (r : Replacement S N P Q G) (rho : Renaming Q R) :
    (a.replace r).rename rho = a.replace (Replacement.rename rho r) := by
  induction a generalizing Q R with
  | fixed a => rfl
  | pred i args => exact (r i).renameOpen rho args
  | tensor a b ih jh | lolli a b ih jh | conj a b ih jh | plus a b ih jh => simp only [replace, Formula.rename, ih, jh]
  | bang a ih => simp only [replace, Formula.rename, ih]
  | all s a ih | ex s a ih | nabla s allowed a ih => simp only [replace, Formula.rename, ih, Replacement.renameMapTerms]
  | allPred K a ih | exPred K a ih => simp only [replace, Formula.rename, ih, Replacement.renameLift]

theorem Formula.renameReplace {P G} (a : Formula S N P G) {Q R} (rho : Renaming P Q) (r : Replacement S N Q R G) :
    (a.rename rho).replace r = a.replace (Replacement.precompose rho r) := by
  induction a generalizing Q R with
  | fixed a | pred i args => rfl
  | tensor a b ih jh | lolli a b ih jh | conj a b ih jh | plus a b ih jh => simp only [replace, Formula.rename, ih, jh]
  | bang a ih => simp only [replace, Formula.rename, ih]
  | all s a ih | ex s a ih | nabla s allowed a ih => simp only [replace, Formula.rename, ih, Replacement.precomposeMapTerms]
  | allPred K a ih | exPred K a ih => simp only [replace, Formula.rename, ih, Replacement.precomposeLift]

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
