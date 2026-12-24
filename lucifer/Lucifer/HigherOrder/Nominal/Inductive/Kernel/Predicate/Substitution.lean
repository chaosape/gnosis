import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Syntax

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution)
open Scoped (liftIdentity liftComposition)
variable {S : Signature} {N : List (Ty S.arity)} {P : List (List (Ty S.arity))}

theorem Template.substituteIdentity {G} (a : Template S N P G) : a.substitute (identitySubstitution G) = a := by
  match a with
  | .hole i args | .mu b args => simp only [substitute, argsIdentity]
  | .fixed a => simp only [substitute, substituteFormulaIdentity]
  | .tensor a b | .lolli a b | .conj a b | .plus a b => simp only [substitute, substituteIdentity a, substituteIdentity b]
  | .bang a => simp only [substitute, substituteIdentity a]
  | .all s a | .ex s a | .nabla s allowed a => simp only [substitute, liftIdentity, substituteIdentity a]
termination_by structural a

theorem Template.substituteComposition {G H J} (a : Template S N P G) (sigma : Substitution S G H) (tau : Substitution S H J) :
    (a.substitute sigma).substitute tau = a.substitute (composeSubstitution sigma tau) := by
  match a with
  | .hole i args | .mu b args => simp only [substitute, argsComposition]
  | .fixed a => simp only [substitute, substituteFormulaComposition]
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [substitute, substituteComposition a sigma tau, substituteComposition b sigma tau]
  | .bang a => simp only [substitute, substituteComposition a sigma tau]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substitute, substituteComposition a (liftSubstitution s sigma) (liftSubstitution s tau), liftComposition]
termination_by structural a

theorem Template.instantiateSubstitution {G H} (a : Template S N P G) (rho : Assignment S N P) (sigma : Substitution S G H) :
    (a.substitute sigma).instantiate rho = substituteFormula sigma (a.instantiate rho) := by
  match a with
  | .hole i args => exact (substituteFormulaComposition args sigma (rho i)).symm
  | .fixed a | .mu b args => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [substitute, instantiate, substituteFormula, instantiateSubstitution a rho sigma, instantiateSubstitution b rho sigma]
  | .bang a => simp only [substitute, instantiate, substituteFormula, instantiateSubstitution a rho sigma]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substitute, instantiate, substituteFormula, instantiateSubstitution a rho (liftSubstitution s sigma)]
termination_by structural a

theorem Definition.substituteIdentity {K G} (b : Definition S N P K G) : b.substitute (identitySubstitution G) = b := by
  match b with
  | .recur args => simp only [substitute, argsIdentity]
  | .fixed a => simp only [substitute, Template.substituteIdentity]
  | .tensor a b | .conj a b | .plus a b => simp only [substitute, substituteIdentity a, substituteIdentity b]
  | .lolli a b => simp only [substitute, Template.substituteIdentity, substituteIdentity b]
  | .bang b => simp only [substitute, substituteIdentity b]
  | .all s a | .ex s a | .nabla s allowed a => simp only [substitute, liftIdentity, substituteIdentity a]
termination_by structural b

theorem Definition.substituteComposition {K G H J} (a : Definition S N P K G)
    (sigma : Substitution S G H) (tau : Substitution S H J) :
    (a.substitute sigma).substitute tau = a.substitute (composeSubstitution sigma tau) := by
  match a with
  | .recur args => simp only [substitute, argsComposition]
  | .fixed a => simp only [substitute, Template.substituteComposition]
  | .tensor a b | .conj a b | .plus a b =>
    simp only [substitute, substituteComposition a sigma tau, substituteComposition b sigma tau]
  | .lolli a b => simp only [substitute, Template.substituteComposition, substituteComposition b sigma tau]
  | .bang a => simp only [substitute, substituteComposition a sigma tau]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substitute, substituteComposition a (liftSubstitution s sigma) (liftSubstitution s tau), liftComposition]
termination_by structural a

theorem Definition.instantiateSubstitution {K G H} (a : Definition S N P K G)
    (rho : Assignment S N P) (sigma : Substitution S G H) :
    (a.substitute sigma).instantiate rho = (a.instantiate rho).substitute sigma := by
  match a with
  | .recur args => rfl
  | .fixed a => simp only [substitute, instantiate, Body.substitute, Template.instantiateSubstitution]
  | .tensor a b | .conj a b | .plus a b =>
    simp only [substitute, instantiate, Body.substitute, instantiateSubstitution a rho sigma, instantiateSubstitution b rho sigma]
  | .lolli a b => simp only [substitute, instantiate, Body.substitute, Template.instantiateSubstitution, instantiateSubstitution b rho sigma]
  | .bang a => simp only [substitute, instantiate, Body.substitute, instantiateSubstitution a rho sigma]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substitute, instantiate, Body.substitute, instantiateSubstitution a rho (liftSubstitution s sigma)]
termination_by structural a

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
