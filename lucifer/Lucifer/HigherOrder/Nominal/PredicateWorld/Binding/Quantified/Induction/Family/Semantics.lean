import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Encoding
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Semantics

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
open Inductive.Kernel.Predicate (Slot Valuation)
open Inductive.Mutual.Nested
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P : List (List (Ty S.arity))} {G K : List (Ty S.arity)}

theorem allPredicatesMeaning (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (R) (a : Formula S N (R ++ P) G) (r) :
    (allPredicates R a).interp M rho env r <->
      forall values : Valuation M R, a.interp M (Slots.join values rho) env r := by
  induction R with
  | nil => exact .intro (fun member _ => member) (fun member => member (fun i => nomatch i))
  | cons K R ih =>
    rw [allPredicates, ih]
    constructor
    . intro member values
      have same : @Eq (Valuation M ((K :: R) ++ P))
          (cons (values .here) (Slots.join (fun i => values (.there i)) rho)) (Slots.join values rho) := by
        funext J i
        cases i <;> rfl
      have result := member (fun i => values (.there i)) (values .here)
      rw [same] at result
      exact result
    . intro member values head
      have same : @Eq (Valuation M ((K :: R) ++ P))
          (cons head (Slots.join values rho)) (Slots.join (cons head values) rho) := by
        funext J i
        cases i <;> rfl
      change a.interp M (cons head (Slots.join values rho)) env r
      rw [same]
      exact member (cons head values)

theorem bundleMeaning (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (R) (f : {K : List (Ty S.arity)} -> Slot R K -> Formula S N P G) (r) :
    (bundle R f).interp M rho env r <-> forall {K} (i : Slot R K), (f i).interp M rho env r := by
  induction R with
  | nil => exact .intro (fun _ _ i => nomatch i) (fun _ => True.intro)
  | cons K R ih =>
    change ((f .here).interp M rho env r /\ (bundle R (fun i => f (.there i))).interp M rho env r) <-> _
    rw [ih]
    exact .intro (fun h _ i => match i with | .here => h.1 | .there j => h.2 j)
      (fun h => .intro (h .here) (fun i => h (.there i)))

def Prefixed (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G)
    (b : Bodies S N R P G) (values : Valuation M R) : Prop :=
  forall {K} (i : Slot R K) (args : Environment M.toModel K) r,
    (b i).interp M (Slots.join values rho) (joinEnvironment M K G args env) r ->
      ((values i).toFun args).predicate.toFun r

theorem stepOnDiscard (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G)
    (b : Bodies S N R P G) (values : Valuation M R) (closed : Prefixed M rho env b values)
    {r} (discard : M.resources.discard r) : (step b).interp M (Slots.join values rho) env r := by
  apply (bundleMeaning M (Slots.join values rho) env R _ r).mpr
  intro K i
  apply (allArgumentsMeaning M (Slots.join values rho) env K _ r).mpr
  intro args x y join input
  change ((Slots.join values rho (Slots.left P i)).toFun
    (substituteEnvironment M.toModel (formalArguments K G) (joinEnvironment M K G args env))).predicate.toFun y
  rw [Slots.joinLeft, formalEnvironment]
  exact ((values i).toFun args).stable (M.resources.pcm.comm join) discard (closed i args x input)

/-- Minimality uses arbitrary supported families, independently of source
    derivations, soundness, candidates and all cut theorems. -/
theorem leastBelowPrefixed (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G)
    (b : Bodies S N R P G) (values : Valuation M R) (closed : Prefixed M rho env b values)
    (i : Slot R K) (args : Substitution S K G) {r} (member : (leastAt b i args).interp M rho env r) :
    ((values i).toFun (substituteEnvironment M.toModel args env)).predicate.toFun r := by
  have boxed : M.resources.bang ((step b).interp M (Slots.join values rho) env) M.resources.pcm.unit :=
    M.resources.bangGreatest M.resources.discardPersistent
      (fun _ discard => stepOnDiscard M rho env b values closed discard) _ M.resources.empty
  have result := (allPredicatesMeaning M rho env R _ r).mp member values M.resources.pcm.unit r
    ((M.resources.pcm.leftId r r).mpr rfl) boxed
  change ((Slots.join values rho (Slots.left P i)).toFun (substituteEnvironment M.toModel args env)).predicate.toFun r at result
  rw [Slots.joinLeft] at result
  exact result

def semanticLeast (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G)
    (b : Bodies S N R P G) : Valuation M R := fun i => ((least b i).abstract M).toFun (rho,env)

theorem semanticLeastBelowPrefixed (M : Scoped.SupportedModel S N) (rho : Valuation M P)
    (env : Environment M.toModel G) (b : Bodies S N R P G) (values : Valuation M R)
    (closed : Prefixed M rho env b values) (i : Slot R K) (args : Environment M.toModel K) {r}
    (member : ((semanticLeast M rho env b i).toFun args).predicate.toFun r) :
    ((values i).toFun args).predicate.toFun r := by
  change ((((least b i).abstract M).toFun (rho,env)).toFun args).predicate.toFun r at member
  rw [Formula.abstractMeaning] at member
  have raised : Prefixed M rho (joinEnvironment M K G args env) (substitute b (captureArguments K G)) values := by
    intro J j more resource input
    change ((b j).substitute (underArguments J (captureArguments K G))).interp M _ _ _ at input
    rw [Formula.interpSubstitution, underEnvironment, captureEnvironment] at input
    exact closed j more resource input
  have result := leastBelowPrefixed M rho (joinEnvironment M K G args env) _ values raised i (formalArguments K G) member
  rw [formalEnvironment] at result
  exact result

theorem valuationInstantiate (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G)
    (values : Replacement S N R P G) :
    @Eq (Valuation M (R ++ P)) (Replacement.valuation M (instantiate values) rho env)
      (Slots.join (fun i => ((values i).abstract M).toFun (rho,env)) rho) := by
  funext K i
  apply Slots.cases (P := R) (Q := P) (k := i)
  . intro J j
    simp only [Replacement.valuation, instantiate, Slots.joinLeft]
  . intro J j
    simp only [Replacement.valuation, instantiate, Slots.joinRight]
    exact congrArg (fun r : Valuation M P => r j) (Replacement.valuationIdentity M rho env)

theorem fillMeaning (M : Scoped.SupportedModel S N) (rho : Valuation M P) (env : Environment M.toModel G)
    (b : Bodies S N R P G) (values : Replacement S N R P G) (i : Slot R K) (args : Environment M.toModel K) :
    (fill b values i).interp M rho (joinEnvironment M K G args env) =
      (b i).interp M (Slots.join (fun i => ((values i).abstract M).toFun (rho,env)) rho) (joinEnvironment M K G args env) := by
  rw [fill, Formula.interpReplace, Replacement.valuationMapTerms, captureEnvironment, valuationInstantiate]

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
