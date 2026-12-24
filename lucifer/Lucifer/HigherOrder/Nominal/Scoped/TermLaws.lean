import Lucifer.HigherOrder.Quantified.Substitution

namespace Lucifer.HigherOrder.Nominal.Scoped
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution
  weakeningSubstitution instantiateSubstitution substitute substituteByWeakening)
variable {S : Signature} {G H K : List (Ty S.arity)}

def freshTerm (s : Ty S.arity) : Term S (s :: G) s := .var .here

theorem substituteTermIdentity {s} (t : Term S G s) : substitute (identitySubstitution G) t = t :=
  substIdentity t

theorem substituteComposition (sigma : Substitution S G H) (tau : Substitution S H K)
    {s} (t : Term S G s) : substitute tau (substitute sigma t) = substitute (composeSubstitution sigma tau) t :=
  substComposition t sigma tau

theorem liftIdentity (s : Ty S.arity) :
    (liftSubstitution s (identitySubstitution G) : Substitution S (s :: G) (s :: G)) =
      (identitySubstitution (s :: G) : Substitution S (s :: G) (s :: G)) := by
  funext A v
  cases v <;> rfl

theorem liftComposition (sigma : Substitution S G H) (tau : Substitution S H K) (s : Ty S.arity) :
    (composeSubstitution (liftSubstitution s sigma) (liftSubstitution s tau) : Substitution S (s :: G) (s :: K)) =
      (liftSubstitution s (composeSubstitution sigma tau) : Substitution S (s :: G) (s :: K)) := by
  funext A v
  cases v with
  | here => rfl
  | there v => exact substWeaken (sigma v) tau

theorem substituteWeaken (sigma : Substitution S G H) (s : Ty S.arity) {t} (value : Term S G t) :
    substitute (liftSubstitution s sigma) (weaken s value) = weaken s (substitute sigma value) :=
  substWeaken value sigma

theorem instantiateWeakenTerm (s : Ty S.arity) (x : Term S G s) {t} (value : Term S G t) :
    substitute (instantiateSubstitution s x) (weaken s value) = value := HigherOrder.instantiateWeaken value x

@[simp] theorem substituteFreshTerm (s : Ty S.arity) (sigma : Substitution S G H) :
    substitute (liftSubstitution s sigma) (freshTerm s) = freshTerm s := rfl

theorem substitutionInstantiateComposition (sigma : Substitution S G H) (s : Ty S.arity) (t : Term S G s) :
    (composeSubstitution (instantiateSubstitution s t) sigma : Substitution S (s :: G) H) =
      (composeSubstitution (liftSubstitution s sigma) (instantiateSubstitution s (substitute sigma t)) :
        Substitution S (s :: G) H) := by
  funext A v
  cases v with
  | here => rfl
  | there v => exact (HigherOrder.instantiateWeaken (sigma v) (subst sigma t)).symm

end Lucifer.HigherOrder.Nominal.Scoped
