import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.ReplacementIdentity

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution weakeningSubstitution liftSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

theorem appendComposition {K G H J} (args : Substitution S K H) (capture : Substitution S G H) (sigma : Substitution S H J) :
    @Eq (Substitution S (K ++ G) J) (composeSubstitution (appendSubstitution args capture) sigma)
      (appendSubstitution (composeSubstitution args sigma) (composeSubstitution capture sigma)) := by
  induction K with
  | nil => rfl
  | cons s K ih =>
    funext t v
    cases v with
    | here => rfl
    | there v => exact congrArg (fun f : Substitution S (K ++ G) J => f v) (ih (fun i => args (.there i)))

theorem underIdentity (K G : List (Ty S.arity)) :
    @Eq (Substitution S (K ++ G) (K ++ G)) (underArguments K (identitySubstitution G)) (identitySubstitution _) := by
  induction K with
  | nil => rfl
  | cons s K ih =>
    simp only [underArguments, ih]
    exact Scoped.liftIdentity s

theorem underComposition {G H J} (K : List (Ty S.arity)) (sigma : Substitution S G H) (tau : Substitution S H J) :
    @Eq (Substitution S (K ++ G) (K ++ J)) (composeSubstitution (underArguments K sigma) (underArguments K tau))
      (underArguments K (composeSubstitution sigma tau)) := by
  induction K with
  | nil => rfl
  | cons s K ih => simp only [underArguments, Scoped.liftComposition, ih]

theorem underAppend {G H J} (K : List (Ty S.arity)) (sigma : Substitution S G H)
    (args : Substitution S K J) (capture : Substitution S H J) :
    @Eq (Substitution S (K ++ G) J) (composeSubstitution (underArguments K sigma) (appendSubstitution args capture))
      (appendSubstitution args (composeSubstitution sigma capture)) := by
  induction K with
  | nil => rfl
  | cons s K ih =>
    funext t v
    cases v with
    | here => rfl
    | there v =>
      change subst (appendSubstitution args capture) (weaken s (underArguments K sigma v)) = _
      rw [weaken, substRename]
      exact congrArg (fun f : Substitution S (K ++ G) J => f v) (ih (fun i => args (.there i)))

theorem captureUnder {G H} (K : List (Ty S.arity)) (sigma : Substitution S G H) :
    @Eq (Substitution S G (K ++ H)) (composeSubstitution (captureArguments K G) (underArguments K sigma))
      (composeSubstitution sigma (captureArguments K H)) := by
  induction K with
  | nil => exact (Inductive.Positive.argsIdentity sigma).symm
  | cons s K ih =>
    funext t v
    change weaken s (underArguments K sigma (captureVar K v)) = subst (captureArguments (s :: K) H) (sigma v)
    have eq := congrArg (fun f : Substitution S G (K ++ H) => f v) ih
    change underArguments K sigma (captureVar K v) = subst (captureArguments K H) (sigma v) at eq
    rw [eq, weaken, renameSubst]
    rfl

theorem captureOpen {K G} (args : Substitution S K G) :
    @Eq (Substitution S G G) (composeSubstitution (captureArguments K G) (appendSubstitution args (identitySubstitution G)))
      (identitySubstitution G) := by
  funext s v
  exact appendCapture args _ v

theorem appendReconstruct (K G : List (Ty S.arity)) :
    @Eq (Substitution S (K ++ G) (K ++ G)) (appendSubstitution (formalArguments K G) (captureArguments K G))
      (identitySubstitution _) := by
  induction K with
  | nil => rfl
  | cons s K ih =>
    funext t v
    cases v with
    | here => rfl
    | there v =>
      have eq := congrArg (fun f : Substitution S (K ++ G) (s :: K ++ G) => f v)
        (appendComposition (formalArguments K G) (captureArguments K G) (weakeningSubstitution s))
      rw [ih] at eq
      exact eq.symm

theorem weakenLift {G H} (s : Ty S.arity) (sigma : Substitution S G H) :
    @Eq (Substitution S G (s :: H)) (composeSubstitution (weakeningSubstitution s) (liftSubstitution s sigma))
      (composeSubstitution sigma (weakeningSubstitution s)) := by
  funext t v
  exact (Lucifer.HigherOrder.Quantified.substituteByWeakening s (sigma v)).symm

theorem Formula.openSubstitution {P K G H} (a : Formula S N P (K ++ G)) (args : Substitution S K G)
    (sigma : Substitution S G H) :
    (a.openArguments args).substitute sigma = (a.substitute (underArguments K sigma)).openArguments (composeSubstitution args sigma) := by
  simp only [openArguments, substituteComposition, appendComposition, underAppend, Inductive.Positive.argsIdentity]
  rfl

theorem Formula.openRaised {P K G} (a : Formula S N P (K ++ G)) :
    (a.substitute (underArguments K (captureArguments K G))).openArguments (formalArguments K G) = a := by
  rw [openArguments, substituteComposition, underAppend, Inductive.Positive.argsIdentity, appendReconstruct, substituteIdentity]

theorem Replacement.mapTermsIdentity {P Q G} (r : Replacement S N P Q G) :
    @Eq (Replacement S N P Q G) (Replacement.mapTerms r (identitySubstitution G)) r := by
  funext K i
  exact (congrArg (fun sigma => (r i).substitute sigma) (underIdentity K G)).trans ((r i).substituteIdentity)

theorem Replacement.mapTermsComposition {P Q G H J} (r : Replacement S N P Q G)
    (sigma : Substitution S G H) (tau : Substitution S H J) :
    @Eq (Replacement S N P Q J) (Replacement.mapTerms (Replacement.mapTerms r sigma) tau)
      (Replacement.mapTerms r (composeSubstitution sigma tau)) := by
  funext K i
  exact ((r i).substituteComposition _ _).trans (congrArg (fun sigma => (r i).substitute sigma) (underComposition K sigma tau))

theorem Replacement.liftMapTerms {P Q G H} (K : List (Ty S.arity)) (r : Replacement S N P Q G) (sigma : Substitution S G H) :
    @Eq (Replacement S N (K :: P) (K :: Q) H) (Replacement.mapTerms (Replacement.lift K r) sigma)
      (Replacement.lift K (Replacement.mapTerms r sigma)) := by
  funext J i
  cases i with
  | here =>
    change Formula.pred .here _ = Formula.pred .here _
    congr 1
    funext s v
    exact underFormal sigma v
  | there i => exact (r i).renameSubstitute _ _

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
