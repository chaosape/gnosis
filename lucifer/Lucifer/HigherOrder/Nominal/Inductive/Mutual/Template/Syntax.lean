import Lucifer.HigherOrder.Nominal.Inductive.Mutual.Single
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Binding

namespace Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template
open Kernel.Predicate (Slot)
open Quantified (identitySubstitution liftSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

/- Interpret the existing explicit predicate-template syntax at arbitrary
    formulas of the simultaneous kernel, including dependent block encodings.
    This binds no new object predicate quantifier. -/
mutual
  def instantiate (rho : Assignment S N P) {G} (a : Kernel.Predicate.Template S N P G) : Formula S N G :=
    match a with
    | .hole i args => substituteFormula args (rho i)
    | .fixed a => Single.embed a
    | .tensor a b => .tensor (instantiate rho a) (instantiate rho b)
    | .lolli a b => .lolli (instantiate rho a) (instantiate rho b)
    | .conj a b => .conj (instantiate rho a) (instantiate rho b)
    | .plus a b => .plus (instantiate rho a) (instantiate rho b)
    | .bang a => .bang (instantiate rho a)
    | .all s a => .all s (instantiate rho a)
    | .ex s a => .ex s (instantiate rho a)
    | .nabla s allowed a => .nabla s allowed (instantiate rho a)
    | .mu b args => .mu (Single.singleFamily (instantiateBody rho b)) .here args
  def instantiateBody (rho : Assignment S N P) {K G} (b : Kernel.Predicate.Definition S N P K G) : Body S N [K] G :=
    match b with
    | .recur args => .recur .here args
    | .fixed a => .fixed (instantiate rho a)
    | .tensor a b => .tensor (instantiateBody rho a) (instantiateBody rho b)
    | .conj a b => .conj (instantiateBody rho a) (instantiateBody rho b)
    | .plus a b => .plus (instantiateBody rho a) (instantiateBody rho b)
    | .lolli a b => .lolli (instantiate rho a) (instantiateBody rho b)
    | .bang a => .bang (instantiateBody rho a)
    | .all s a => .all s (instantiateBody rho a)
    | .ex s a => .ex s (instantiateBody rho a)
    | .nabla s allowed a => .nabla s allowed (instantiateBody rho a)
end

theorem instantiateSubstitution {G H} (a : Kernel.Predicate.Template S N P G)
    (rho : Assignment S N P) (sigma : Substitution S G H) :
    instantiate rho (a.substitute sigma) = substituteFormula sigma (instantiate rho a) := by
  match a with
  | .hole i args => exact (substituteFormulaComposition args sigma (rho i)).symm
  | .fixed a => exact Single.embedSubstitution a sigma
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [Kernel.Predicate.Template.substitute, instantiate, substituteFormula,
      instantiateSubstitution a rho sigma, instantiateSubstitution b rho sigma]
  | .bang a => simp only [Kernel.Predicate.Template.substitute, instantiate, substituteFormula, instantiateSubstitution a rho sigma]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [Kernel.Predicate.Template.substitute, instantiate, substituteFormula, instantiateSubstitution a rho (liftSubstitution s sigma)]
  | .mu b args => rfl
termination_by structural a

theorem instantiateBodySubstitution {K G H} (b : Kernel.Predicate.Definition S N P K G)
    (rho : Assignment S N P) (sigma : Substitution S G H) :
    instantiateBody rho (b.substitute sigma) = (instantiateBody rho b).substitute sigma := by
  match b with
  | .recur args => rfl
  | .fixed a => simp only [Kernel.Predicate.Definition.substitute, instantiateBody, Body.substitute, instantiateSubstitution]
  | .tensor a b | .conj a b | .plus a b =>
    simp only [Kernel.Predicate.Definition.substitute, instantiateBody, Body.substitute,
      instantiateBodySubstitution a rho sigma, instantiateBodySubstitution b rho sigma]
  | .lolli a b | .bang b =>
    simp only [Kernel.Predicate.Definition.substitute, instantiateBody, Body.substitute,
      instantiateSubstitution, instantiateBodySubstitution b rho sigma]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [Kernel.Predicate.Definition.substitute, instantiateBody, Body.substitute,
      instantiateBodySubstitution a rho (liftSubstitution s sigma)]
termination_by structural b

mutual
  theorem instantiateBind {G} (a : Kernel.Predicate.Template S N P G)
      (theta : Kernel.Predicate.Replacement S N P Q) (rho : Assignment S N Q) :
      instantiate rho (a.bind theta) = instantiate (fun i => instantiate rho (theta i)) a := by
    match a with
    | .hole i args => exact instantiateSubstitution (theta i) rho args
    | .fixed a => rfl
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [Kernel.Predicate.Template.bind, instantiate, instantiateBind a theta rho, instantiateBind b theta rho]
    | .bang a => simp only [Kernel.Predicate.Template.bind, instantiate, instantiateBind a theta rho]
    | .all s a | .ex s a | .nabla s allowed a => simp only [Kernel.Predicate.Template.bind, instantiate, instantiateBind a theta rho]
    | .mu b args => simp only [Kernel.Predicate.Template.bind, instantiate, instantiateBodyBind b theta rho]
  theorem instantiateBodyBind {K G} (b : Kernel.Predicate.Definition S N P K G)
      (theta : Kernel.Predicate.Replacement S N P Q) (rho : Assignment S N Q) :
      instantiateBody rho (b.bind theta) = instantiateBody (fun i => instantiate rho (theta i)) b := by
    match b with
    | .recur args => rfl
    | .fixed a => simp only [Kernel.Predicate.Definition.bind, instantiateBody, instantiateBind]
    | .tensor a b | .conj a b | .plus a b =>
      simp only [Kernel.Predicate.Definition.bind, instantiateBody, instantiateBodyBind a theta rho, instantiateBodyBind b theta rho]
    | .lolli a b | .bang b => simp only [Kernel.Predicate.Definition.bind, instantiateBody, instantiateBind, instantiateBodyBind b theta rho]
    | .all s a | .ex s a | .nabla s allowed a => simp only [Kernel.Predicate.Definition.bind, instantiateBody, instantiateBodyBind a theta rho]
end

/- Old instantiation is preserved exactly by the checked kernel embedding. -/
mutual
  theorem instantiateEmbed {G} (a : Kernel.Predicate.Template S N P G)
      (rho : Kernel.Predicate.Assignment S N P) :
      instantiate (fun i => Single.embed (rho i)) a = Single.embed (a.instantiate rho) := by
    match a with
    | .hole i args => exact (Single.embedSubstitution (rho i) args).symm
    | .fixed a => rfl
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [Kernel.Predicate.Template.instantiate, instantiate, Single.embed, instantiateEmbed a rho, instantiateEmbed b rho]
    | .bang a => simp only [Kernel.Predicate.Template.instantiate, instantiate, Single.embed, instantiateEmbed a rho]
    | .all s a | .ex s a | .nabla s allowed a => simp only [Kernel.Predicate.Template.instantiate, instantiate, Single.embed, instantiateEmbed a rho]
    | .mu b args => simp only [Kernel.Predicate.Template.instantiate, instantiate, Single.embed, instantiateBodyEmbed b rho]
  theorem instantiateBodyEmbed {K G} (b : Kernel.Predicate.Definition S N P K G)
      (rho : Kernel.Predicate.Assignment S N P) :
      instantiateBody (fun i => Single.embed (rho i)) b = Single.embedBody (b.instantiate rho) := by
    match b with
    | .recur args => rfl
    | .fixed a => simp only [Kernel.Predicate.Definition.instantiate, instantiateBody, Single.embedBody, instantiateEmbed]
    | .tensor a b | .conj a b | .plus a b =>
      simp only [Kernel.Predicate.Definition.instantiate, instantiateBody, Single.embedBody, instantiateBodyEmbed a rho, instantiateBodyEmbed b rho]
    | .lolli a b | .bang b =>
      simp only [Kernel.Predicate.Definition.instantiate, instantiateBody, Single.embedBody, instantiateEmbed, instantiateBodyEmbed b rho]
    | .all s a | .ex s a | .nabla s allowed a =>
      simp only [Kernel.Predicate.Definition.instantiate, instantiateBody, Single.embedBody, instantiateBodyEmbed a rho]
end

end Lucifer.HigherOrder.Nominal.Inductive.Mutual.Template
