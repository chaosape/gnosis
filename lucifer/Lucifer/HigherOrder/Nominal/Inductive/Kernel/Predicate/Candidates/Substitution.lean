import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates.Representation
import Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Binding

namespace Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
open Kernel.Phase
open Lucifer.HigherOrder.Quantified (liftSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P Q : List (List (Ty S.arity))}

mutual
  theorem instantiation {G} (a : Template S N P G) (rho : Assignment S N P) :
      @Eq (Phase.Predicate S N G) (interpret (formulaValuation rho) a) (interpretFormula (a.instantiate rho)) := by
    match a with
    | .hole i args => exact (interpretFormulaSubstitution (rho i) args).symm
    | .fixed a => rfl
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [Template.instantiate, interpret, interpretFormula, instantiation a rho, instantiation b rho]
    | .bang a | .all s a | .ex s a | .nabla s allowed a =>
      simp only [Template.instantiate, interpret, interpretFormula, instantiation a rho]
    | .mu b args =>
      have eq : @Eq (Phase.Predicate S N _ -> Phase.Predicate S N _) (interpretDefinition (formulaValuation rho) b)
          (interpretBody (b.instantiate rho)) := by funext x; exact definitionInstantiation b rho x
      simp only [Template.instantiate, interpret, interpretFormula, eq]
  theorem definitionInstantiation {K G} (a : Definition S N P K G) (rho : Assignment S N P) (x : Phase.Predicate S N K) :
      @Eq (Phase.Predicate S N G) (interpretDefinition (formulaValuation rho) a x) (interpretBody (a.instantiate rho) x) := by
    match a with
    | .recur args => rfl
    | .fixed a => exact instantiation a rho
    | .tensor a b | .conj a b | .plus a b =>
      simp only [Definition.instantiate, interpretDefinition, interpretBody, definitionInstantiation a rho x, definitionInstantiation b rho x]
    | .lolli a b => simp only [Definition.instantiate, interpretDefinition, interpretBody, instantiation a rho, definitionInstantiation b rho x]
    | .bang a | .all s a | .ex s a | .nabla s allowed a =>
      simp only [Definition.instantiate, interpretDefinition, interpretBody, definitionInstantiation a rho x]
end

theorem substitution {G H} (v : Valuation S N P) (a : Template S N P G) (sigma : Substitution S G H) :
    @Eq (Phase.Predicate S N H) (interpret v (a.substitute sigma)) (reindex sigma (interpret v a)) := by
  match a with
  | .hole i args | .mu b args => exact (reindexComposition args sigma _).symm
  | .fixed a => exact interpretFormulaSubstitution a sigma
  | .tensor a b => simp only [Template.substitute, interpret, substitution v a sigma, substitution v b sigma, tensorReindex]
  | .lolli a b => simp only [Template.substitute, interpret, substitution v a sigma, substitution v b sigma, lolliReindex]
  | .conj a b => simp only [Template.substitute, interpret, substitution v a sigma, substitution v b sigma]; rfl
  | .plus a b => simp only [Template.substitute, interpret, substitution v a sigma, substitution v b sigma, plusReindex]
  | .bang a => simp only [Template.substitute, interpret, substitution v a sigma, bangReindex]
  | .all s a => simp only [Template.substitute, interpret, substitution v a (liftSubstitution s sigma), allReindex]
  | .ex s a => simp only [Template.substitute, interpret, substitution v a (liftSubstitution s sigma), exReindex]
  | .nabla s allowed a => simp only [Template.substitute, interpret, substitution v a (liftSubstitution s sigma), nablaReindex]
termination_by structural a

theorem definitionSubstitution {K G H} (v : Valuation S N P) (a : Definition S N P K G)
    (sigma : Substitution S G H) (x : Phase.Predicate S N K) :
    @Eq (Phase.Predicate S N H) (interpretDefinition v (a.substitute sigma) x) (reindex sigma (interpretDefinition v a x)) := by
  match a with
  | .recur args => exact (reindexComposition args sigma _).symm
  | .fixed a => exact substitution v a sigma
  | .tensor a b => simp only [Definition.substitute, interpretDefinition, definitionSubstitution v a sigma x, definitionSubstitution v b sigma x, tensorReindex]
  | .lolli a b => simp only [Definition.substitute, interpretDefinition, substitution v a sigma, definitionSubstitution v b sigma x, lolliReindex]
  | .conj a b => simp only [Definition.substitute, interpretDefinition, definitionSubstitution v a sigma x, definitionSubstitution v b sigma x]; rfl
  | .plus a b => simp only [Definition.substitute, interpretDefinition, definitionSubstitution v a sigma x, definitionSubstitution v b sigma x, plusReindex]
  | .bang a => simp only [Definition.substitute, interpretDefinition, definitionSubstitution v a sigma x, bangReindex]
  | .all s a => simp only [Definition.substitute, interpretDefinition, definitionSubstitution v a (liftSubstitution s sigma) x, allReindex]
  | .ex s a => simp only [Definition.substitute, interpretDefinition, definitionSubstitution v a (liftSubstitution s sigma) x, exReindex]
  | .nabla s allowed a => simp only [Definition.substitute, interpretDefinition, definitionSubstitution v a (liftSubstitution s sigma) x, nablaReindex]
termination_by structural a

mutual
  theorem replacement {G} (a : Template S N P G) (theta : Replacement S N P Q) (v : Valuation S N Q) :
      @Eq (Phase.Predicate S N G) (interpret v (a.bind theta)) (interpret (fun i => interpret v (theta i)) a) := by
    match a with
    | .hole i args => exact substitution v (theta i) args
    | .fixed a => rfl
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [Template.bind, interpret, replacement a theta v, replacement b theta v]
    | .bang a | .all s a | .ex s a | .nabla s allowed a => simp only [Template.bind, interpret, replacement a theta v]
    | .mu b args =>
      have eq : @Eq (Phase.Predicate S N _ -> Phase.Predicate S N _) (interpretDefinition v (b.bind theta))
          (interpretDefinition (fun i => interpret v (theta i)) b) := by funext x; exact definitionReplacement b theta v x
      simp only [Template.bind, interpret, eq]
  theorem definitionReplacement {K G} (a : Definition S N P K G) (theta : Replacement S N P Q)
      (v : Valuation S N Q) (x : Phase.Predicate S N K) :
      @Eq (Phase.Predicate S N G) (interpretDefinition v (a.bind theta) x) (interpretDefinition (fun i => interpret v (theta i)) a x) := by
    match a with
    | .recur args => rfl
    | .fixed a => exact replacement a theta v
    | .tensor a b | .conj a b | .plus a b =>
      simp only [Definition.bind, interpretDefinition, definitionReplacement a theta v x, definitionReplacement b theta v x]
    | .lolli a b => simp only [Definition.bind, interpretDefinition, replacement a theta v, definitionReplacement b theta v x]
    | .bang a | .all s a | .ex s a | .nabla s allowed a =>
      simp only [Definition.bind, interpretDefinition, definitionReplacement a theta v x]
end

end Lucifer.HigherOrder.Nominal.Inductive.Kernel.Predicate.Candidates
