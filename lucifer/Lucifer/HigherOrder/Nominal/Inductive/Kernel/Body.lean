import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Syntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel
open Lucifer.HigherOrder.Quantified (composeSubstitution identitySubstitution liftSubstitution)
open Scoped (liftIdentity liftComposition)
variable {S : Signature} {N : List (Ty S.arity)}
namespace Body

def fill {K} (P : Formula S N K) : {G : List (Ty S.arity)} -> Body S N K G -> Formula S N G
  | _, .recur args => substituteFormula args P
  | _, .fixed A => A
  | _, .tensor A B => .tensor (A.fill P) (B.fill P)
  | _, .conj A B => .conj (A.fill P) (B.fill P)
  | _, .plus A B => .plus (A.fill P) (B.fill P)
  | _, .lolli A B => .lolli A (B.fill P)
  | _, .bang A => .bang (A.fill P)
  | _, .all s A => .all s (A.fill P)
  | _, .ex s A => .ex s (A.fill P)
  | _, .nabla s allowed A => .nabla s allowed (A.fill P)

def substitute {K} : {G H : List (Ty S.arity)} -> Substitution S G H -> Body S N K G -> Body S N K H
  | _, _, sigma, .recur args => .recur (composeSubstitution args sigma)
  | _, _, sigma, .fixed A => .fixed (substituteFormula sigma A)
  | _, _, sigma, .tensor A B => .tensor (A.substitute sigma) (B.substitute sigma)
  | _, _, sigma, .conj A B => .conj (A.substitute sigma) (B.substitute sigma)
  | _, _, sigma, .plus A B => .plus (A.substitute sigma) (B.substitute sigma)
  | _, _, sigma, .lolli A B => .lolli (substituteFormula sigma A) (B.substitute sigma)
  | _, _, sigma, .bang A => .bang (A.substitute sigma)
  | _, _, sigma, .all s A => .all s (A.substitute (liftSubstitution s sigma))
  | _, _, sigma, .ex s A => .ex s (A.substitute (liftSubstitution s sigma))
  | _, _, sigma, .nabla s allowed A => .nabla s allowed (A.substitute (liftSubstitution s sigma))

def bind {K J} (P : Body S N J K) : {G : List (Ty S.arity)} -> Body S N K G -> Body S N J G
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

theorem fillSubstitution {K G H} (a : Body S N K G) (sigma : Substitution S G H) (p : Formula S N K) :
    (a.substitute sigma).fill p = substituteFormula sigma (a.fill p) := by
  match a with
  | .recur args => exact (substituteFormulaComposition args sigma p).symm
  | .fixed a => rfl
  | .tensor a b | .conj a b | .plus a b =>
    simp only [substitute, fill, fillSubstitution a sigma p, fillSubstitution b sigma p, substituteFormula]
  | .lolli a b | .bang b => simp only [substitute, fill, fillSubstitution b sigma p, substituteFormula]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substitute, fill, fillSubstitution a (liftSubstitution s sigma) p, substituteFormula]
termination_by structural a

theorem substituteIdentity {K G} (a : Body S N K G) : a.substitute (identitySubstitution G) = a := by
  match a with
  | .recur args => exact congrArg Body.recur (argsIdentity args)
  | .fixed a => exact congrArg Body.fixed (substituteFormulaIdentity a)
  | .tensor a b | .conj a b | .plus a b => simp only [substitute, substituteIdentity a, substituteIdentity b]
  | .lolli a b => simp only [substitute, substituteIdentity b, substituteFormulaIdentity]
  | .bang b => simp only [substitute, substituteIdentity b]
  | .all s a | .ex s a | .nabla s allowed a => simp only [substitute, liftIdentity, substituteIdentity a]
termination_by structural a

theorem substituteComposition {K G H J} (a : Body S N K G) (sigma : Substitution S G H) (tau : Substitution S H J) :
    (a.substitute sigma).substitute tau = a.substitute (composeSubstitution sigma tau) := by
  match a with
  | .recur args => exact congrArg Body.recur (argsComposition args sigma tau)
  | .fixed a => exact congrArg Body.fixed (substituteFormulaComposition sigma tau a)
  | .tensor a b | .conj a b | .plus a b =>
    simp only [substitute, substituteComposition a sigma tau, substituteComposition b sigma tau]
  | .lolli a b => simp only [substitute, substituteComposition b sigma tau, substituteFormulaComposition]
  | .bang b => simp only [substitute, substituteComposition b sigma tau]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substitute, substituteComposition a (liftSubstitution s sigma) (liftSubstitution s tau), liftComposition]
termination_by structural a

theorem fillBind {K J G} (a : Body S N K G) (b : Body S N J K) (p : Formula S N J) :
    (bind b a).fill p = a.fill (b.fill p) := by
  match a with
  | .recur args => exact b.fillSubstitution args p
  | .fixed a => rfl
  | .tensor a c | .conj a c | .plus a c => simp only [bind, fill, fillBind a b p, fillBind c b p]
  | .lolli a c | .bang c => simp only [bind, fill, fillBind c b p]
  | .all s a | .ex s a | .nabla s allowed a => simp only [bind, fill, fillBind a b p]
termination_by structural a

theorem substituteBind {K J G H} (a : Body S N K G) (b : Body S N J K) (sigma : Substitution S G H) :
    (bind b a).substitute sigma = bind b (a.substitute sigma) := by
  match a with
  | .recur args => exact b.substituteComposition args sigma
  | .fixed a => rfl
  | .tensor a c | .conj a c | .plus a c => simp only [bind, substitute, substituteBind a b sigma, substituteBind c b sigma]
  | .lolli a c | .bang c => simp only [bind, substitute, substituteBind c b sigma]
  | .all s a | .ex s a | .nabla s allowed a => simp only [bind, substitute, substituteBind a b (liftSubstitution s sigma)]
termination_by structural a

theorem bindIdentity {K G} (a : Body S N K G) : bind (.recur (identitySubstitution K)) a = a := by
  match a with
  | .recur args | .fixed _ => rfl
  | .tensor a b | .conj a b | .plus a b => simp only [bind, bindIdentity a, bindIdentity b]
  | .lolli a b | .bang b => simp only [bind, bindIdentity b]
  | .all s a | .ex s a | .nabla s allowed a => simp only [bind, bindIdentity a]
termination_by structural a

theorem bindAssociative {K J L G} (a : Body S N K G) (b : Body S N J K) (c : Body S N L J) :
    bind c (bind b a) = bind (bind c b) a := by
  match a with
  | .recur args => exact (b.substituteBind c args).symm
  | .fixed a => rfl
  | .tensor a d | .conj a d | .plus a d => simp only [bind, bindAssociative a b c, bindAssociative d b c]
  | .lolli a d | .bang d => simp only [bind, bindAssociative d b c]
  | .all s a | .ex s a | .nabla s allowed a => simp only [bind, bindAssociative a b c]
termination_by structural a

end Body

/-- A definition viewed at its formal arguments, including for induction
    invariants. Calls in other scopes are substitutions of this formula. -/
def definition {K} (b : Body S N K K) : Formula S N K := .mu b (identitySubstitution K)

theorem definitionInstance {K G} (b : Body S N K K) (args : Substitution S K G) :
    substituteFormula args (definition b) = .mu b args := rfl

end Lucifer.HigherOrder.Nominal.Inductive.Kernel
