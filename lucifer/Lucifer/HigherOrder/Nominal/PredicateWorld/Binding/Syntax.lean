import Lucifer.HigherOrder.Nominal.Inductive.Positive.Syntax

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
open Inductive.Kernel.Predicate (Slot)
open Lucifer.HigherOrder.Quantified (composeSubstitution liftSubstitution identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)}

/-- Deeply embedded binder syntax. Fixed leaves embed the full checked
    positive calculus. This syntax alone introduces no derivability rules.
    Predicate slots and term variables have separate typed indices. -/
inductive Formula (S : Signature) (N : List (Ty S.arity)) :
    List (List (Ty S.arity)) -> List (Ty S.arity) -> Type where
  | fixed {P G} (a : Inductive.Positive.Formula S N G) : Formula S N P G
  | pred {P G K} (i : Slot P K) (args : Substitution S K G) : Formula S N P G
  | tensor {P G} (a b : Formula S N P G) : Formula S N P G
  | lolli {P G} (a b : Formula S N P G) : Formula S N P G
  | conj {P G} (a b : Formula S N P G) : Formula S N P G
  | plus {P G} (a b : Formula S N P G) : Formula S N P G
  | bang {P G} (a : Formula S N P G) : Formula S N P G
  | all {P G} (s : Ty S.arity) (a : Formula S N P (s :: G)) : Formula S N P G
  | ex {P G} (s : Ty S.arity) (a : Formula S N P (s :: G)) : Formula S N P G
  | nabla {P G} (s : Ty S.arity) (allowed : List.Mem s N) (a : Formula S N P (s :: G)) : Formula S N P G
  | allPred {P G} (K : List (Ty S.arity)) (a : Formula S N (K :: P) G) : Formula S N P G
  | exPred {P G} (K : List (Ty S.arity)) (a : Formula S N (K :: P) G) : Formula S N P G

abbrev Renaming (P Q : List (List (Ty S.arity))) := {K : List (Ty S.arity)} -> Slot P K -> Slot Q K

def liftRenaming {P Q} (K : List (Ty S.arity)) (rho : Renaming P Q) : Renaming (K :: P) (K :: Q) :=
  fun i => match i with | .here => .here | .there j => .there (rho j)

theorem liftRenamingIdentity (P : List (List (Ty S.arity))) (K : List (Ty S.arity)) :
    @Eq (Renaming (K :: P) (K :: P)) (liftRenaming K (fun i => i)) (fun i => i) := by
  funext J i
  cases i <;> rfl

theorem liftRenamingComposition {P Q R} (K : List (Ty S.arity)) (rho : Renaming P Q) (eta : Renaming Q R) :
    @Eq (Renaming (K :: P) (K :: R)) (fun i => liftRenaming K eta (liftRenaming K rho i))
      (liftRenaming K (fun i => eta (rho i))) := by
  funext J i
  cases i <;> rfl

def Formula.rename {P Q G} (rho : Renaming P Q) : Formula S N P G -> Formula S N Q G
  | .fixed a => .fixed a
  | .pred i args => .pred (rho i) args
  | .tensor a b => .tensor (a.rename rho) (b.rename rho)
  | .lolli a b => .lolli (a.rename rho) (b.rename rho)
  | .conj a b => .conj (a.rename rho) (b.rename rho)
  | .plus a b => .plus (a.rename rho) (b.rename rho)
  | .bang a => .bang (a.rename rho)
  | .all s a => .all s (a.rename rho)
  | .ex s a => .ex s (a.rename rho)
  | .nabla s allowed a => .nabla s allowed (a.rename rho)
  | .allPred K a => .allPred K (a.rename (liftRenaming K rho))
  | .exPred K a => .exPred K (a.rename (liftRenaming K rho))

theorem Formula.renameIdentity {P G} (a : Formula S N P G) : a.rename (fun i => i) = a := by
  induction a <;> simp only [rename, liftRenamingIdentity, *]

theorem Formula.renameComposition {P G} (a : Formula S N P G) {Q R} (rho : Renaming P Q) (eta : Renaming Q R) :
    (a.rename rho).rename eta = a.rename (fun i => eta (rho i)) := by
  induction a generalizing Q R <;> simp only [rename, liftRenamingComposition, *]

def Formula.substitute {P G H} (sigma : Substitution S G H) : Formula S N P G -> Formula S N P H
  | .fixed a => .fixed (Inductive.Positive.substituteFormula sigma a)
  | .pred i args => .pred i (composeSubstitution args sigma)
  | .tensor a b => .tensor (a.substitute sigma) (b.substitute sigma)
  | .lolli a b => .lolli (a.substitute sigma) (b.substitute sigma)
  | .conj a b => .conj (a.substitute sigma) (b.substitute sigma)
  | .plus a b => .plus (a.substitute sigma) (b.substitute sigma)
  | .bang a => .bang (a.substitute sigma)
  | .all s a => .all s (a.substitute (liftSubstitution s sigma))
  | .ex s a => .ex s (a.substitute (liftSubstitution s sigma))
  | .nabla s allowed a => .nabla s allowed (a.substitute (liftSubstitution s sigma))
  | .allPred K a => .allPred K (a.substitute sigma)
  | .exPred K a => .exPred K (a.substitute sigma)

theorem Formula.substituteIdentity {P G} (a : Formula S N P G) : a.substitute (identitySubstitution G) = a := by
  induction a <;> simp only [substitute, Scoped.liftIdentity, Inductive.Positive.argsIdentity,
    Inductive.Positive.substituteFormulaIdentity, *]

theorem Formula.substituteComposition {P G H J} (a : Formula S N P G)
    (sigma : Substitution S G H) (tau : Substitution S H J) :
    (a.substitute sigma).substitute tau = a.substitute (composeSubstitution sigma tau) := by
  induction a generalizing H J <;> simp only [substitute, Inductive.Positive.argsComposition,
    Inductive.Positive.substituteFormulaComposition, Scoped.liftComposition, *]

theorem Formula.renameSubstitute {P Q G H} (a : Formula S N P G) (rho : Renaming P Q) (sigma : Substitution S G H) :
    (a.rename rho).substitute sigma = (a.substitute sigma).rename rho := by
  induction a generalizing Q H <;> simp only [rename, substitute, *]

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding
