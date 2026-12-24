import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Substitution

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
open Lucifer.HigherOrder.Quantified (identitySubstitution composeSubstitution liftSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P Q R : List (List (Ty S.arity))}

abbrev Replacement (S : Signature) (N : List (Ty S.arity)) (P Q : List (List (Ty S.arity))) :=
  {K : List (Ty S.arity)} -> Slot P K -> Template S N Q K

def identity : Replacement S N P P := fun i => .hole i (identitySubstitution _)

mutual
  def Template.bind (theta : Replacement S N P Q) {G} (a : Template S N P G) : Template S N Q G :=
    match a with
    | .hole i args => (theta i).substitute args
    | .fixed a => .fixed a
    | .tensor a b => .tensor (a.bind theta) (b.bind theta)
    | .lolli a b => .lolli (a.bind theta) (b.bind theta)
    | .conj a b => .conj (a.bind theta) (b.bind theta)
    | .plus a b => .plus (a.bind theta) (b.bind theta)
    | .bang a => .bang (a.bind theta)
    | .all s a => .all s (a.bind theta)
    | .ex s a => .ex s (a.bind theta)
    | .nabla s allowed a => .nabla s allowed (a.bind theta)
    | .mu b args => .mu (b.bind theta) args
  def Definition.bind (theta : Replacement S N P Q) {K G} (a : Definition S N P K G) : Definition S N Q K G :=
    match a with
    | .recur args => .recur args
    | .fixed a => .fixed (a.bind theta)
    | .tensor a b => .tensor (a.bind theta) (b.bind theta)
    | .lolli a b => .lolli (a.bind theta) (b.bind theta)
    | .conj a b => .conj (a.bind theta) (b.bind theta)
    | .plus a b => .plus (a.bind theta) (b.bind theta)
    | .bang a => .bang (a.bind theta)
    | .all s a => .all s (a.bind theta)
    | .ex s a => .ex s (a.bind theta)
    | .nabla s allowed a => .nabla s allowed (a.bind theta)
end

theorem Template.bindSubstitution {G H} (a : Template S N P G) (theta : Replacement S N P Q) (sigma : Substitution S G H) :
    (a.substitute sigma).bind theta = (a.bind theta).substitute sigma := by
  match a with
  | .hole i args => exact (Template.substituteComposition (theta i) args sigma).symm
  | .fixed a | .mu b args => rfl
  | .tensor a b | .lolli a b | .conj a b | .plus a b =>
    simp only [substitute, bind, bindSubstitution a theta sigma, bindSubstitution b theta sigma]
  | .bang a => simp only [substitute, bind, bindSubstitution a theta sigma]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substitute, bind, bindSubstitution a theta (liftSubstitution s sigma)]
termination_by structural a

theorem Definition.bindSubstitution {K G H} (a : Definition S N P K G)
    (theta : Replacement S N P Q) (sigma : Substitution S G H) :
    (a.substitute sigma).bind theta = (a.bind theta).substitute sigma := by
  match a with
  | .recur args => rfl
  | .fixed a => simp only [substitute, bind, Template.bindSubstitution]
  | .tensor a b | .conj a b | .plus a b =>
    simp only [substitute, bind, bindSubstitution a theta sigma, bindSubstitution b theta sigma]
  | .lolli a b => simp only [substitute, bind, Template.bindSubstitution, bindSubstitution b theta sigma]
  | .bang a => simp only [substitute, bind, bindSubstitution a theta sigma]
  | .all s a | .ex s a | .nabla s allowed a =>
    simp only [substitute, bind, bindSubstitution a theta (liftSubstitution s sigma)]
termination_by structural a

mutual
  theorem Template.bindIdentity {G} (a : Template S N P G) :
      a.bind identity = a := by
    match a with
    | .hole i args => rfl
    | .fixed a => rfl
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [Template.bind, Template.bindIdentity a, Template.bindIdentity b]
    | .bang a => simp only [Template.bind, Template.bindIdentity a]
    | .all s a | .ex s a | .nabla s allowed a => simp only [Template.bind, Template.bindIdentity a]
    | .mu b args => simp only [Template.bind, Definition.bindIdentity b]
  theorem Definition.bindIdentity {K G} (a : Definition S N P K G) :
      a.bind identity = a := by
    match a with
    | .recur args => rfl
    | .fixed a => simp only [Definition.bind, Template.bindIdentity]
    | .tensor a b | .conj a b | .plus a b =>
      simp only [Definition.bind, Definition.bindIdentity a, Definition.bindIdentity b]
    | .lolli a b => simp only [Definition.bind, Template.bindIdentity, Definition.bindIdentity b]
    | .bang a => simp only [Definition.bind, Definition.bindIdentity a]
    | .all s a | .ex s a | .nabla s allowed a => simp only [Definition.bind, Definition.bindIdentity a]
end

mutual
  theorem Template.bindComposition {G} (a : Template S N P G) (theta : Replacement S N P Q) (eta : Replacement S N Q R) :
      (a.bind theta).bind eta = a.bind (fun i => (theta i).bind eta) := by
    match a with
    | .hole i args => exact Template.bindSubstitution (theta i) eta args
    | .fixed a => rfl
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [Template.bind, Template.bindComposition a theta eta, Template.bindComposition b theta eta]
    | .bang a => simp only [Template.bind, Template.bindComposition a theta eta]
    | .all s a | .ex s a | .nabla s allowed a => simp only [Template.bind, Template.bindComposition a theta eta]
    | .mu b args => simp only [Template.bind, Definition.bindComposition b theta eta]
  theorem Definition.bindComposition {K G} (a : Definition S N P K G) (theta : Replacement S N P Q) (eta : Replacement S N Q R) :
      (a.bind theta).bind eta = a.bind (fun i => (theta i).bind eta) := by
    match a with
    | .recur args => rfl
    | .fixed a => simp only [Definition.bind, Template.bindComposition]
    | .tensor a b | .conj a b | .plus a b =>
      simp only [Definition.bind, Definition.bindComposition a theta eta, Definition.bindComposition b theta eta]
    | .lolli a b => simp only [Definition.bind, Template.bindComposition, Definition.bindComposition b theta eta]
    | .bang a => simp only [Definition.bind, Definition.bindComposition a theta eta]
    | .all s a | .ex s a | .nabla s allowed a => simp only [Definition.bind, Definition.bindComposition a theta eta]
end

mutual
  theorem Template.instantiateBind {G} (a : Template S N P G) (theta : Replacement S N P Q) (rho : Assignment S N Q) :
      (a.bind theta).instantiate rho = a.instantiate (fun i => (theta i).instantiate rho) := by
    match a with
    | .hole i args => exact Template.instantiateSubstitution (theta i) rho args
    | .fixed a => rfl
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [Template.bind, Template.instantiate, Template.instantiateBind a theta rho, Template.instantiateBind b theta rho]
    | .bang a => simp only [Template.bind, Template.instantiate, Template.instantiateBind a theta rho]
    | .all s a | .ex s a | .nabla s allowed a => simp only [Template.bind, Template.instantiate, Template.instantiateBind a theta rho]
    | .mu b args => simp only [Template.bind, Template.instantiate, Definition.instantiateBind b theta rho]
  theorem Definition.instantiateBind {K G} (a : Definition S N P K G) (theta : Replacement S N P Q) (rho : Assignment S N Q) :
      (a.bind theta).instantiate rho = a.instantiate (fun i => (theta i).instantiate rho) := by
    match a with
    | .recur args => rfl
    | .fixed a => simp only [Definition.bind, Definition.instantiate, Template.instantiateBind]
    | .tensor a b | .conj a b | .plus a b =>
      simp only [Definition.bind, Definition.instantiate, Definition.instantiateBind a theta rho, Definition.instantiateBind b theta rho]
    | .lolli a b => simp only [Definition.bind, Definition.instantiate, Template.instantiateBind, Definition.instantiateBind b theta rho]
    | .bang a => simp only [Definition.bind, Definition.instantiate, Definition.instantiateBind a theta rho]
    | .all s a | .ex s a | .nabla s allowed a => simp only [Definition.bind, Definition.instantiate, Definition.instantiateBind a theta rho]
end

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate
