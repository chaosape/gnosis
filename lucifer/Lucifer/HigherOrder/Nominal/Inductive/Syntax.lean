import Lucifer.HigherOrder.Nominal.Scoped.Syntax

namespace Lucifer.HigherOrder.Nominal.Inductive
open Lucifer.HigherOrder.Quantified (composeSubstitution identitySubstitution liftSubstitution weakeningSubstitution)

/-- A positive body with one typed predicate parameter. Its formal argument
    context K is independent of the local term context. Recursive calls carry
    a simultaneous substitution for all arguments, not a metalogical function
    returning a formula. Negative recursive occurrences are excluded. -/
inductive Body (S : Signature) (N K : List (Ty S.arity)) : List (Ty S.arity) -> Type where
  | recur {G} (arguments : Substitution S K G) : Body S N K G
  | fixed {G} (A : Scoped.Formula S N G) : Body S N K G
  | tensor {G} (A B : Body S N K G) : Body S N K G
  | conj {G} (A B : Body S N K G) : Body S N K G
  | plus {G} (A B : Body S N K G) : Body S N K G
  | lolli {G} (domain : Scoped.Formula S N G) (codomain : Body S N K G) : Body S N K G
  | bang {G} (A : Body S N K G) : Body S N K G
  | all {G} (s : Ty S.arity) (A : Body S N K (s :: G)) : Body S N K G
  | ex {G} (s : Ty S.arity) (A : Body S N K (s :: G)) : Body S N K G
  | nabla {G} (s : Ty S.arity) (allowed : List.Mem s N) (A : Body S N K (s :: G)) : Body S N K G

variable {S : Signature} {N K G H J : List (Ty S.arity)}
namespace Body

def fill (P : Scoped.Formula S N K) : {G : List (Ty S.arity)} -> Body S N K G -> Scoped.Formula S N G
  | _, .recur args => Scoped.substituteFormula args P
  | _, .fixed A => A
  | _, .tensor A B => .tensor (A.fill P) (B.fill P)
  | _, .conj A B => .conj (A.fill P) (B.fill P)
  | _, .plus A B => .plus (A.fill P) (B.fill P)
  | _, .lolli A B => .lolli A (B.fill P)
  | _, .bang A => .bang (A.fill P)
  | _, .all s A => .all s (A.fill P)
  | _, .ex s A => .ex s (A.fill P)
  | _, .nabla s allowed A => .nabla s allowed (A.fill P)

def substitute : {G H : List (Ty S.arity)} -> Substitution S G H -> Body S N K G -> Body S N K H
  | _, _, sigma, .recur args => .recur (composeSubstitution args sigma)
  | _, _, sigma, .fixed A => .fixed (Scoped.substituteFormula sigma A)
  | _, _, sigma, .tensor A B => .tensor (A.substitute sigma) (B.substitute sigma)
  | _, _, sigma, .conj A B => .conj (A.substitute sigma) (B.substitute sigma)
  | _, _, sigma, .plus A B => .plus (A.substitute sigma) (B.substitute sigma)
  | _, _, sigma, .lolli A B => .lolli (Scoped.substituteFormula sigma A) (B.substitute sigma)
  | _, _, sigma, .bang A => .bang (A.substitute sigma)
  | _, _, sigma, .all s A => .all s (A.substitute (liftSubstitution s sigma))
  | _, _, sigma, .ex s A => .ex s (A.substitute (liftSubstitution s sigma))
  | _, _, sigma, .nabla s allowed A => .nabla s allowed (A.substitute (liftSubstitution s sigma))

theorem fillSubstitution (A : Body S N K G) (sigma : Substitution S G H) (P : Scoped.Formula S N K) :
    (A.substitute sigma).fill P = Scoped.substituteFormula sigma (A.fill P) := by
  induction A generalizing H with
  | recur args => exact (Scoped.substituteFormulaComposition args sigma P).symm
  | fixed A => rfl
  | tensor A B ih jh | conj A B ih jh | plus A B ih jh => simp only [substitute, fill, ih, jh, Scoped.substituteFormula]
  | lolli A B ih => simp only [substitute, fill, ih, Scoped.substituteFormula]
  | bang A ih => simp only [substitute, fill, ih, Scoped.substituteFormula]
  | all s A ih | ex s A ih | nabla s allowed A ih => simp only [substitute, fill, ih, Scoped.substituteFormula]

theorem substituteIdentity (A : Body S N K G) : A.substitute (identitySubstitution G) = A := by
  induction A with
  | recur args =>
    apply congrArg Body.recur
    funext s v
    exact substIdentity (args v)
  | fixed A => exact congrArg Body.fixed (Scoped.substituteFormulaIdentity A)
  | tensor A B ih jh | conj A B ih jh | plus A B ih jh => simp only [substitute, ih, jh]
  | lolli A B ih => simp only [substitute, ih, Scoped.substituteFormulaIdentity]
  | bang A ih => exact congrArg Body.bang ih
  | all s A ih | ex s A ih | nabla s allowed A ih => simp only [substitute, Scoped.liftIdentity, ih]

theorem substituteComposition (A : Body S N K G) (sigma : Substitution S G H) (tau : Substitution S H J) :
    (A.substitute sigma).substitute tau = A.substitute (composeSubstitution sigma tau) := by
  induction A generalizing H J with
  | recur args =>
    apply congrArg Body.recur
    funext s v
    exact substComposition (args v) sigma tau
  | fixed A => exact congrArg Body.fixed (Scoped.substituteFormulaComposition sigma tau A)
  | tensor A B ih jh | conj A B ih jh | plus A B ih jh => simp only [substitute, ih, jh]
  | lolli A B ih => simp only [substitute, ih, Scoped.substituteFormulaComposition]
  | bang A ih => simp only [substitute, ih]
  | all s A ih | ex s A ih | nabla s allowed A ih => simp only [substitute, ih, Scoped.liftComposition]

/-- Compose predicate bodies by replacing the parameter with a second body.
    Argument substitution crosses every term binder capture-avoidably. -/
def bind (P : Body S N J K) : {G : List (Ty S.arity)} -> Body S N K G -> Body S N J G
  | _, .recur args => P.substitute args
  | _, .fixed A => .fixed A
  | _, .tensor A B => .tensor (bind P A) (bind P B)
  | _, .conj A B => .conj (bind P A) (bind P B)
  | _, .plus A B => .plus (bind P A) (bind P B)
  | _, .lolli A B => .lolli A (bind P B)
  | _, .bang A => .bang (bind P A)
  | _, .all s A => .all s (bind P A)
  | _, .ex s A => .ex s (bind P A)
  | _, .nabla s allowed A => .nabla s allowed (bind P A)

theorem fillBind (A : Body S N K G) (B : Body S N J K) (P : Scoped.Formula S N J) :
    (bind B A).fill P = A.fill (B.fill P) := by
  induction A with
  | recur args => exact B.fillSubstitution args P
  | fixed A => rfl
  | tensor A B ih jh | conj A B ih jh | plus A B ih jh => simp only [bind, fill, ih, jh]
  | lolli A B ih => simp only [bind, fill, ih]
  | bang A ih => simp only [bind, fill, ih]
  | all s A ih | ex s A ih | nabla s allowed A ih => simp only [bind, fill, ih]

theorem substituteBind (A : Body S N K G) (B : Body S N J K) (sigma : Substitution S G H) :
    (bind B A).substitute sigma = bind B (A.substitute sigma) := by
  induction A generalizing H with
  | recur args => exact B.substituteComposition args sigma
  | fixed A => rfl
  | tensor A B ih jh | conj A B ih jh | plus A B ih jh => simp only [bind, substitute, ih, jh]
  | lolli A B ih | bang B ih => simp only [bind, substitute, ih]
  | all s A ih | ex s A ih | nabla s allowed A ih => simp only [bind, substitute, ih]

theorem bindIdentity (A : Body S N K G) : bind (.recur (identitySubstitution K)) A = A := by
  induction A with
  | recur args => rfl
  | fixed A => rfl
  | tensor A B ih jh | conj A B ih jh | plus A B ih jh => simp only [bind, ih, jh]
  | lolli A B ih | bang B ih => simp only [bind, ih]
  | all s A ih | ex s A ih | nabla s allowed A ih => simp only [bind, ih]

theorem bindAssociative {L : List (Ty S.arity)} (A : Body S N K G) (B : Body S N J K) (C : Body S N L J) :
    bind C (bind B A) = bind (bind C B) A := by
  induction A with
  | recur args => exact (B.substituteBind C args).symm
  | fixed A => rfl
  | tensor A B ih jh | conj A B ih jh | plus A B ih jh => simp only [bind, ih, jh]
  | lolli A B ih | bang B ih => simp only [bind, ih]
  | all s A ih | ex s A ih | nabla s allowed A ih => simp only [bind, ih]

end Body
end Lucifer.HigherOrder.Nominal.Inductive
