import Lucifer.HigherOrder.Nominal.Inductive.Positive.Syntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Positive
open Lucifer.HigherOrder.Quantified (composeSubstitution identitySubstitution liftSubstitution)
open Scoped (liftIdentity liftComposition)
variable {S : Signature} {N : List (Ty S.arity)} {polarity : Bool}
open Kernel.Predicate (Slot)
namespace Pattern

def fill {P} {polarity} (rho : Assignment S N P) : {G : List (Ty S.arity)} -> Pattern S N P polarity G -> Formula S N G
  | _, .recur i args => substituteFormula args (rho i)
  | _, .fixed A => A
  | _, .tensor A B => .tensor (A.fill rho) (B.fill rho)
  | _, .conj A B => .conj (A.fill rho) (B.fill rho)
  | _, .plus A B => .plus (A.fill rho) (B.fill rho)
  | _, .lolli A B => .lolli (A.fill rho) (B.fill rho)
  | _, .bang A => .bang (A.fill rho)
  | _, .all s A => .all s (A.fill rho)
  | _, .ex s A => .ex s (A.fill rho)
  | _, .nabla s allowed A => .nabla s allowed (A.fill rho)

def substitute {P} {polarity} : {G H : List (Ty S.arity)} -> Substitution S G H -> Pattern S N P polarity G -> Pattern S N P polarity H
  | _, _, sigma, .recur i args => .recur i (composeSubstitution args sigma)
  | _, _, sigma, .fixed A => .fixed (substituteFormula sigma A)
  | _, _, sigma, .tensor A B => .tensor (A.substitute sigma) (B.substitute sigma)
  | _, _, sigma, .conj A B => .conj (A.substitute sigma) (B.substitute sigma)
  | _, _, sigma, .plus A B => .plus (A.substitute sigma) (B.substitute sigma)
  | _, _, sigma, .lolli A B => .lolli (A.substitute sigma) (B.substitute sigma)
  | _, _, sigma, .bang A => .bang (A.substitute sigma)
  | _, _, sigma, .all s A => .all s (A.substitute (liftSubstitution s sigma))
  | _, _, sigma, .ex s A => .ex s (A.substitute (liftSubstitution s sigma))
  | _, _, sigma, .nabla s allowed A => .nabla s allowed (A.substitute (liftSubstitution s sigma))

def bind {P Q} {polarity} (rho : {K : List (Ty S.arity)} -> Slot P K -> Body S N Q K) : {G : List (Ty S.arity)} -> Pattern S N P polarity G -> Pattern S N Q polarity G
  | _, .recur i args => (rho i).substitute args
  | _, .fixed A => .fixed A
  | _, .tensor A B => .tensor (bind rho A) (bind rho B)
  | _, .conj A B => .conj (bind rho A) (bind rho B)
  | _, .plus A B => .plus (bind rho A) (bind rho B)
  | _, .lolli A B => .lolli (bind rho A) (bind rho B)
  | _, .bang A => .bang (bind rho A)
  | _, .all s A => .all s (bind rho A)
  | _, .ex s A => .ex s (bind rho A)
  | _, .nabla s allowed A => .nabla s allowed (bind rho A)

theorem fillSubstitution {polarity} {P G H} (a : Pattern S N P polarity G) (sigma : Substitution S G H) (p : Assignment S N P) :
    (a.substitute sigma).fill p = substituteFormula sigma (a.fill p) := by
  match a with
  | .recur i args => exact (substituteFormulaComposition args sigma (p i)).symm
  | .fixed a => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [substitute, fill, fillSubstitution a sigma p, fillSubstitution b sigma p, substituteFormula]
  | .bang b => simp only [substitute, fill, fillSubstitution b sigma p, substituteFormula]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substitute, fill, fillSubstitution a (liftSubstitution s sigma) p, substituteFormula]
termination_by structural a

theorem substituteIdentity {polarity} {P G} (a : Pattern S N P polarity G) : a.substitute (identitySubstitution G) = a := by
  match a with
  | .recur i args => exact congrArg (Pattern.recur i) (argsIdentity args)
  | .fixed a => exact congrArg Pattern.fixed (substituteFormulaIdentity a)
  | .tensor a b | .lolli a b | .conj a b | .plus a b => simp only [substitute, substituteIdentity a, substituteIdentity b]
  | .bang b => simp only [substitute, substituteIdentity b]
  | .all s a | .ex s a | .nabla s allowed a => simp only [substitute, liftIdentity, substituteIdentity a]
termination_by structural a

theorem substituteComposition {polarity} {P G H J} (a : Pattern S N P polarity G) (sigma : Substitution S G H) (tau : Substitution S H J) :
    (a.substitute sigma).substitute tau = a.substitute (composeSubstitution sigma tau) := by
  match a with
  | .recur i args => exact congrArg (Pattern.recur i) (argsComposition args sigma tau)
  | .fixed a => exact congrArg Pattern.fixed (substituteFormulaComposition sigma tau a)
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [substitute, substituteComposition a sigma tau, substituteComposition b sigma tau]
  | .bang b => simp only [substitute, substituteComposition b sigma tau]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substitute, substituteComposition a (liftSubstitution s sigma) (liftSubstitution s tau), liftComposition]
termination_by structural a

theorem fillBind {polarity} {P Q G} (a : Pattern S N P polarity G) (b : {K : List (Ty S.arity)} -> Slot P K -> Body S N Q K) (p : Assignment S N Q) :
    (bind b a).fill p = a.fill (fun i => (b i).fill p) := by
  match a with
  | .recur i args => exact (b i).fillSubstitution args p
  | .fixed a => rfl
  | .tensor a c | .lolli a c | .conj a c | .plus a c => simp only [bind, fill, fillBind a b p, fillBind c b p]
  | .bang c => simp only [bind, fill, fillBind c b p]
  | .all s a | .ex s a | .nabla s allowed a => simp only [bind, fill, fillBind a b p]
termination_by structural a

theorem substituteBind {polarity} {P Q G H} (a : Pattern S N P polarity G) (b : {K : List (Ty S.arity)} -> Slot P K -> Body S N Q K) (sigma : Substitution S G H) :
    (bind b a).substitute sigma = bind b (a.substitute sigma) := by
  match a with
  | .recur i args => exact (b i).substituteComposition args sigma
  | .fixed a => rfl
  | .tensor a c | .lolli a c | .conj a c | .plus a c => simp only [bind, substitute, substituteBind a b sigma, substituteBind c b sigma]
  | .bang c => simp only [bind, substitute, substituteBind c b sigma]
  | .all s a | .ex s a | .nabla s allowed a => simp only [bind, substitute, substituteBind a b (liftSubstitution s sigma)]
termination_by structural a

theorem bindIdentity {polarity} {P G} (a : Pattern S N P polarity G) : bind (fun i => .recur i (identitySubstitution _)) a = a := by
  match a with
  | .recur i args | .fixed _ => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b => simp only [bind, bindIdentity a, bindIdentity b]
  | .bang b => simp only [bind, bindIdentity b]
  | .all s a | .ex s a | .nabla s allowed a => simp only [bind, bindIdentity a]
termination_by structural a

theorem bindAssociative {polarity} {P Q R G} (a : Pattern S N P polarity G) (b : {K : List (Ty S.arity)} -> Slot P K -> Body S N Q K) (c : {K : List (Ty S.arity)} -> Slot Q K -> Body S N R K) :
    bind c (bind b a) = bind (fun i => bind c (b i)) a := by
  match a with
  | .recur i args => exact ((b i).substituteBind c args).symm
  | .fixed a => rfl
  | .tensor a d | .lolli a d | .conj a d | .plus a d => simp only [bind, bindAssociative a b c, bindAssociative d b c]
  | .bang d => simp only [bind, bindAssociative d b c]
  | .all s a | .ex s a | .nabla s allowed a => simp only [bind, bindAssociative a b c]
termination_by structural a

end Pattern

/-- All components at their formal arguments. Every recursive occurrence is
    replaced by the corresponding call to the same family. -/
def definition {P} (b : Family S N P) : Assignment S N P :=
  fun i => .mu b i (identitySubstitution _)

theorem definitionInstance {P K G} (b : Family S N P) (i : Slot P K) (args : Substitution S K G) :
    substituteFormula args (definition b i) = .mu b i args := rfl

end Lucifer.HigherOrder.Nominal.Inductive.Positive
