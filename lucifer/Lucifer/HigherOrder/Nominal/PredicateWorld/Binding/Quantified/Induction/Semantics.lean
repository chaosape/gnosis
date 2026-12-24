import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Encoding
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.SemanticContext

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
open Inductive (predicateSpace)
open Inductive.Kernel.Predicate (Valuation)
variable {S : Signature} {N : List (Ty S.arity)} {P G K}

theorem allArgumentsMeaning (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (K : List (Ty S.arity)) (a : Formula S N P (K ++ G)) (r) :
    (allArguments K a).interp M rho env r <->
      forall args : Environment M.toModel K, a.interp M rho (joinEnvironment M K G args env) r := by
  induction K with
  | nil => exact .intro (fun member _ => member) (fun member => member PUnit.unit)
  | cons s K ih =>
    rw [allArguments, ih]
    exact .intro (fun member args => member args.2 args.1) (fun member tail head => member (head,tail))

/-- Semantic closure under an arbitrary finitely supported invariant.
    This definition refers to resource interpretations, not object proofs. -/
def Prefixed (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G)
    (body : Operator S N P G K) (invariant : (predicateSpace M K).Carrier) : Prop :=
  forall (args : Environment M.toModel K) r,
    body.interp M (cons invariant rho) (joinEnvironment M K G args env) r ->
      (invariant.toFun args).predicate.toFun r

theorem stepOnDiscard (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G)
    (body : Operator S N P G K) (invariant : (predicateSpace M K).Carrier)
    (closed : Prefixed M rho env body invariant) {r} (discard : M.resources.discard r) :
    (step body).interp M (cons invariant rho) env r := by
  apply (allArgumentsMeaning M (cons invariant rho) env K _ r).mpr
  intro args x y join input
  change (invariant.toFun (substituteEnvironment M.toModel (formalArguments K G)
    (joinEnvironment M K G args env))).predicate.toFun y
  rw [formalEnvironment]
  exact (invariant.toFun args).stable (M.resources.pcm.comm join) discard (closed args x input)

/-- Independent semantic leastness: the encoding is below every supported
    pre-fixed predicate. No derivability, candidate, or cut theorem is used. -/
theorem leastBelowPrefixed (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G)
    (body : Operator S N P G K) (args : Substitution S K G) (invariant : (predicateSpace M K).Carrier)
    (closed : Prefixed M rho env body invariant) {r} (member : (leastAt body args).interp M rho env r) :
    (invariant.toFun (substituteEnvironment M.toModel args env)).predicate.toFun r := by
  have boxed : M.resources.bang ((step body).interp M (cons invariant rho) env) M.resources.pcm.unit :=
    M.resources.bangGreatest M.resources.discardPersistent
      (fun _ discard => stepOnDiscard M rho env body invariant closed discard) _ M.resources.empty
  exact member invariant M.resources.pcm.unit r ((M.resources.pcm.leftId r r).mpr rfl) boxed

def semanticLeast (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G)
    (body : Operator S N P G K) : (predicateSpace M K).Carrier := (least body).abstract M |>.toFun (rho,env)

/-- Leastness holds for every semantic argument, including values not denoted
    by a term. The semantic predicate itself has finite support by construction. -/
theorem semanticLeastBelowPrefixed (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (body : Operator S N P G K) (invariant : (predicateSpace M K).Carrier)
    (closed : Prefixed M rho env body invariant) (args : Environment M.toModel K) {r}
    (member : ((semanticLeast M rho env body).toFun args).predicate.toFun r) :
    (invariant.toFun args).predicate.toFun r := by
  change ((((least body).abstract M).toFun (rho,env)).toFun args).predicate.toFun r at member
  rw [Formula.abstractMeaning] at member
  have raised : Prefixed M rho (joinEnvironment M K G args env)
      (body.substitute (underArguments K (captureArguments K G))) invariant := by
    intro values resource input
    rw [Formula.interpSubstitution, underEnvironment, captureEnvironment] at input
    exact closed values resource input
  have result := leastBelowPrefixed M rho (joinEnvironment M K G args env) _
    (formalArguments K G) invariant raised member
  rw [formalEnvironment] at result
  exact result

theorem fillMeaning (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G)
    (body : Operator S N P G K) (value : Formula S N P (K ++ G)) (args : Environment M.toModel K) :
    (fill body value).interp M rho (joinEnvironment M K G args env) =
      body.interp M (cons ((value.abstract M).toFun (rho,env)) rho) (joinEnvironment M K G args env) := by
  rw [fill, Formula.interpReplace, Replacement.valuationMapTerms, captureEnvironment, Replacement.valuationSingle]

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction
