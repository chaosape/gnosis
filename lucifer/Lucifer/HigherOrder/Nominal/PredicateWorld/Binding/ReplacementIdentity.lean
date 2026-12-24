import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Replacement

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
open Inductive.Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)}

theorem underFormal {K G H} (sigma : Substitution S G H) {s} (v : Var K s) :
    underArguments K sigma (formalVar v) = .var (formalVar v) := by
  induction v with
  | here => rfl
  | there v ih =>
    change weaken _ (underArguments _ sigma (formalVar v)) = _
    rw [ih]
    rfl

theorem Replacement.identityMapTerms {P G H} (sigma : Substitution S G H) :
    @Eq (Replacement S N P P H) (Replacement.mapTerms (Replacement.identity (S := S) (N := N) P G) sigma) (Replacement.identity P H) := by
  funext K i
  change Formula.pred i _ = Formula.pred i _
  congr 1
  funext s v
  exact underFormal sigma v

theorem Replacement.identityLift (P : List (List (Ty S.arity))) (K G : List (Ty S.arity)) :
    @Eq (Replacement S N (K :: P) (K :: P) G) (Replacement.lift K (Replacement.identity (S := S) (N := N) P G)) (Replacement.identity (K :: P) G) := by
  funext J i
  cases i <;> rfl

theorem Formula.replaceIdentity {P G} (a : Formula S N P G) : a.replace (Replacement.identity P G) = a := by
  induction a with
  | fixed a => rfl
  | pred i args => exact formalOpen i args
  | tensor a b ih jh | lolli a b ih jh | conj a b ih jh | plus a b ih jh => simp only [replace, ih, jh]
  | bang a ih => simp only [replace, ih]
  | all s a ih | ex s a ih | nabla s allowed a ih => simp only [replace, Replacement.identityMapTerms, ih]
  | allPred K a ih | exPred K a ih => simp only [replace, Replacement.identityLift, ih]

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
